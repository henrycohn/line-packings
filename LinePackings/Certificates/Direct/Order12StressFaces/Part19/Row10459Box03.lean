module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10459Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10459Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10459 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10459_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10459Pattern row10459Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box10459_3_start : Option (Grid 12) := box10459_3_startRows.map Grid.ofRows
private theorem box10459_3_start_eq : (some (angleStart row10459Pattern row10459Cuts (204896190859312, 205265626766245))) = box10459_3_start := by decide +kernel

private def box10459_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_3_start.bind (run row10459Orientation.signs 7 0xb0832130b3a842969276a0833270))).map Grid.toRows)
private def box10459_3_gram0_run0 : Option (Grid 12) := box10459_3_gram0_run0Rows.map Grid.ofRows
private theorem box10459_3_gram0_run0_eq : (box10459_3_start.bind (run row10459Orientation.signs 7 0xb0832130b3a842969276a0833270)) = box10459_3_gram0_run0 := by decide +kernel

private theorem box10459_3_gram0_run : box10459_3_start.bind (run row10459Orientation.signs 7 0xb0832130b3a842969276a0833270) = box10459_3_gram0_run0 :=
  box10459_3_gram0_run0_eq

private def box10459_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_3_gram0_run0 0 0 4 7 (-116449574837906) false).map Grid.toRows)
private def box10459_3_gram0_left : Option (Grid 12) := box10459_3_gram0_leftRows.map Grid.ofRows
private theorem box10459_3_gram0_left_eq : splitChild? row10459Orientation.signs box10459_3_gram0_run0 0 0 4 7 (-116449574837906) false = box10459_3_gram0_left := by decide +kernel

private def box10459_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_3_gram0_run0 0 0 4 7 (-116449574837906) true).map Grid.toRows)
private def box10459_3_gram0_right : Option (Grid 12) := box10459_3_gram0_rightRows.map Grid.ofRows
private theorem box10459_3_gram0_right_eq : splitChild? row10459Orientation.signs box10459_3_gram0_run0 0 0 4 7 (-116449574837906) true = box10459_3_gram0_right := by decide +kernel

private def box10459_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_3_gram0_left.bind (run row10459Orientation.signs 4 0x75a454a774a554a7))).map Grid.toRows)
private def box10459_3_gram1_run0 : Option (Grid 12) := box10459_3_gram1_run0Rows.map Grid.ofRows
private theorem box10459_3_gram1_run0_eq : (box10459_3_gram0_left.bind (run row10459Orientation.signs 4 0x75a454a774a554a7)) = box10459_3_gram1_run0 := by decide +kernel

private theorem box10459_3_gram1_run : box10459_3_gram0_left.bind (run row10459Orientation.signs 4 0x75a454a774a554a7) = box10459_3_gram1_run0 :=
  box10459_3_gram1_run0_eq

def box10459_3_gram1 : Tree 12 := .close 4 0x75a454a774a554a7
private theorem box10459_3_gram1_checked : box10459_3_gram1.checkToFrom row10459Orientation.signs (fun _ => false) box10459_3_gram0_left = true :=
  Tree.checkToFrom_close_eq box10459_3_gram1_run (by decide +kernel)

private def box10459_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_3_gram0_right.bind (run row10459Orientation.signs 17 0x431054a77495403143104031438054a7749540314380431054a774954031438054a7))).map Grid.toRows)
private def box10459_3_gram2_run0 : Option (Grid 12) := box10459_3_gram2_run0Rows.map Grid.ofRows
private theorem box10459_3_gram2_run0_eq : (box10459_3_gram0_right.bind (run row10459Orientation.signs 17 0x431054a77495403143104031438054a7749540314380431054a774954031438054a7)) = box10459_3_gram2_run0 := by decide +kernel

private theorem box10459_3_gram2_run : box10459_3_gram0_right.bind (run row10459Orientation.signs 17 0x431054a77495403143104031438054a7749540314380431054a774954031438054a7) = box10459_3_gram2_run0 :=
  box10459_3_gram2_run0_eq

private def box10459_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_3_gram2_run0 0 0 3 4 (90148770763226) false).map Grid.toRows)
private def box10459_3_gram2_left : Option (Grid 12) := box10459_3_gram2_leftRows.map Grid.ofRows
private theorem box10459_3_gram2_left_eq : splitChild? row10459Orientation.signs box10459_3_gram2_run0 0 0 3 4 (90148770763226) false = box10459_3_gram2_left := by decide +kernel

private def box10459_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_3_gram2_run0 0 0 3 4 (90148770763226) true).map Grid.toRows)
private def box10459_3_gram2_right : Option (Grid 12) := box10459_3_gram2_rightRows.map Grid.ofRows
private theorem box10459_3_gram2_right_eq : splitChild? row10459Orientation.signs box10459_3_gram2_run0 0 0 3 4 (90148770763226) true = box10459_3_gram2_right := by decide +kernel

private def box10459_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_3_gram2_left.bind (run row10459Orientation.signs 17 0x803140314380b184b4a38143a04340314380b084a04140314380b4a3a18381434031))).map Grid.toRows)
private def box10459_3_gram3_run0 : Option (Grid 12) := box10459_3_gram3_run0Rows.map Grid.ofRows
private theorem box10459_3_gram3_run0_eq : (box10459_3_gram2_left.bind (run row10459Orientation.signs 17 0x803140314380b184b4a38143a04340314380b084a04140314380b4a3a18381434031)) = box10459_3_gram3_run0 := by decide +kernel

private theorem box10459_3_gram3_run : box10459_3_gram2_left.bind (run row10459Orientation.signs 17 0x803140314380b184b4a38143a04340314380b084a04140314380b4a3a18381434031) = box10459_3_gram3_run0 :=
  box10459_3_gram3_run0_eq

private def box10459_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_3_gram3_run0 0 0 4 7 (-77739510720159) false).map Grid.toRows)
private def box10459_3_gram3_left : Option (Grid 12) := box10459_3_gram3_leftRows.map Grid.ofRows
private theorem box10459_3_gram3_left_eq : splitChild? row10459Orientation.signs box10459_3_gram3_run0 0 0 4 7 (-77739510720159) false = box10459_3_gram3_left := by decide +kernel

private def box10459_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_3_gram3_run0 0 0 4 7 (-77739510720159) true).map Grid.toRows)
private def box10459_3_gram3_right : Option (Grid 12) := box10459_3_gram3_rightRows.map Grid.ofRows
private theorem box10459_3_gram3_right_eq : splitChild? row10459Orientation.signs box10459_3_gram3_run0 0 0 4 7 (-77739510720159) true = box10459_3_gram3_right := by decide +kernel

private def box10459_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_3_gram3_left.bind (run row10459Orientation.signs 2 0x705454a7))).map Grid.toRows)
private def box10459_3_gram4_run0 : Option (Grid 12) := box10459_3_gram4_run0Rows.map Grid.ofRows
private theorem box10459_3_gram4_run0_eq : (box10459_3_gram3_left.bind (run row10459Orientation.signs 2 0x705454a7)) = box10459_3_gram4_run0 := by decide +kernel

private theorem box10459_3_gram4_run : box10459_3_gram3_left.bind (run row10459Orientation.signs 2 0x705454a7) = box10459_3_gram4_run0 :=
  box10459_3_gram4_run0_eq

private def box10459_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_3_gram4_run0 0 0 3 4 (67334091241363) false).map Grid.toRows)
private def box10459_3_gram4_left : Option (Grid 12) := box10459_3_gram4_leftRows.map Grid.ofRows
private theorem box10459_3_gram4_left_eq : splitChild? row10459Orientation.signs box10459_3_gram4_run0 0 0 3 4 (67334091241363) false = box10459_3_gram4_left := by decide +kernel

private def box10459_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_3_gram4_run0 0 0 3 4 (67334091241363) true).map Grid.toRows)
private def box10459_3_gram4_right : Option (Grid 12) := box10459_3_gram4_rightRows.map Grid.ofRows
private theorem box10459_3_gram4_right_eq : splitChild? row10459Orientation.signs box10459_3_gram4_run0 0 0 3 4 (67334091241363) true = box10459_3_gram4_right := by decide +kernel

private def box10459_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_3_gram4_left.bind (run row10459Orientation.signs 16 0xba80a840a0b8b0a8a0438043b052b2712170b1845074b4a37083408387437043))).map Grid.toRows)
private def box10459_3_gram5_run0 : Option (Grid 12) := box10459_3_gram5_run0Rows.map Grid.ofRows
private theorem box10459_3_gram5_run0_eq : (box10459_3_gram4_left.bind (run row10459Orientation.signs 16 0xba80a840a0b8b0a8a0438043b052b2712170b1845074b4a37083408387437043)) = box10459_3_gram5_run0 := by decide +kernel

private theorem box10459_3_gram5_run : box10459_3_gram4_left.bind (run row10459Orientation.signs 16 0xba80a840a0b8b0a8a0438043b052b2712170b1845074b4a37083408387437043) = box10459_3_gram5_run0 :=
  box10459_3_gram5_run0_eq

def box10459_3_gram5 : Tree 12 := .close 16 0xba80a840a0b8b0a8a0438043b052b2712170b1845074b4a37083408387437043
private theorem box10459_3_gram5_checked : box10459_3_gram5.checkToFrom row10459Orientation.signs (fun _ => false) box10459_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box10459_3_gram5_run (by decide +kernel)

private def box10459_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_3_gram4_right.bind (run row10459Orientation.signs 16 0x32404210213032404210b184b4a32130b3a8a840324042108143a04380434031))).map Grid.toRows)
private def box10459_3_gram6_run0 : Option (Grid 12) := box10459_3_gram6_run0Rows.map Grid.ofRows
private theorem box10459_3_gram6_run0_eq : (box10459_3_gram4_right.bind (run row10459Orientation.signs 16 0x32404210213032404210b184b4a32130b3a8a840324042108143a04380434031)) = box10459_3_gram6_run0 := by decide +kernel

private theorem box10459_3_gram6_run : box10459_3_gram4_right.bind (run row10459Orientation.signs 16 0x32404210213032404210b184b4a32130b3a8a840324042108143a04380434031) = box10459_3_gram6_run0 :=
  box10459_3_gram6_run0_eq

private def box10459_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_3_gram6_run0 0 0 4 7 (-97094542779033) false).map Grid.toRows)
private def box10459_3_gram6_left : Option (Grid 12) := box10459_3_gram6_leftRows.map Grid.ofRows
private theorem box10459_3_gram6_left_eq : splitChild? row10459Orientation.signs box10459_3_gram6_run0 0 0 4 7 (-97094542779033) false = box10459_3_gram6_left := by decide +kernel

private def box10459_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_3_gram6_run0 0 0 4 7 (-97094542779033) true).map Grid.toRows)
private def box10459_3_gram6_right : Option (Grid 12) := box10459_3_gram6_rightRows.map Grid.ofRows
private theorem box10459_3_gram6_right_eq : splitChild? row10459Orientation.signs box10459_3_gram6_run0 0 0 4 7 (-97094542779033) true = box10459_3_gram6_right := by decide +kernel

private def box10459_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_3_gram6_left.bind (run row10459Orientation.signs 32 0x321032baa2b8b3a8b2a8a397a297218792b6b29682b5a9749374a2549254b9a3b2a342a3714382714231a280a840874085402130321054a72187b29682b574a5a07450749354a2548254b9a37032b27192714231854053403240421095a754a793a491a4a974a1745074b7834273874370432130))).map Grid.toRows)
private def box10459_3_gram7_run0 : Option (Grid 12) := box10459_3_gram7_run0Rows.map Grid.ofRows
private theorem box10459_3_gram7_run0_eq : (box10459_3_gram6_left.bind (run row10459Orientation.signs 32 0x321032baa2b8b3a8b2a8a397a297218792b6b29682b5a9749374a2549254b9a3b2a342a3714382714231a280a840874085402130321054a72187b29682b574a5a07450749354a2548254b9a37032b27192714231854053403240421095a754a793a491a4a974a1745074b7834273874370432130)) = box10459_3_gram7_run0 := by decide +kernel

private def box10459_3_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_3_gram7_run0.bind (run row10459Orientation.signs 26 0x321032baa2b8b3a8b2a8a397a297218792b6b29682b5a9749374a2549254b9a3b2a342a3714382714231a280a840874085402130))).map Grid.toRows)
private def box10459_3_gram7_run32 : Option (Grid 12) := box10459_3_gram7_run32Rows.map Grid.ofRows
private theorem box10459_3_gram7_run32_eq : (box10459_3_gram7_run0.bind (run row10459Orientation.signs 26 0x321032baa2b8b3a8b2a8a397a297218792b6b29682b5a9749374a2549254b9a3b2a342a3714382714231a280a840874085402130)) = box10459_3_gram7_run32 := by decide +kernel

private theorem box10459_3_gram7_run : box10459_3_gram6_left.bind (run row10459Orientation.signs 58 0x321032baa2b8b3a8b2a8a397a297218792b6b29682b5a9749374a2549254b9a3b2a342a3714382714231a280a840874085402130321054a72187b29682b574a5a07450749354a2548254b9a37032b27192714231854053403240421095a754a793a491a4a974a1745074b7834273874370432130) = box10459_3_gram7_run32 :=
  run_from_eq row10459Orientation.signs 32 26 0x321032baa2b8b3a8b2a8a397a297218792b6b29682b5a9749374a2549254b9a3b2a342a3714382714231a280a840874085402130321054a72187b29682b574a5a07450749354a2548254b9a37032b27192714231854053403240421095a754a793a491a4a974a1745074b7834273874370432130 box10459_3_gram7_run0_eq (box10459_3_gram7_run32_eq)

def box10459_3_gram7 : Tree 12 := .close 58 0x321032baa2b8b3a8b2a8a397a297218792b6b29682b5a9749374a2549254b9a3b2a342a3714382714231a280a840874085402130321054a72187b29682b574a5a07450749354a2548254b9a37032b27192714231854053403240421095a754a793a491a4a974a1745074b7834273874370432130
private theorem box10459_3_gram7_checked : box10459_3_gram7.checkToFrom row10459Orientation.signs (fun _ => false) box10459_3_gram6_left = true :=
  Tree.checkToFrom_close_eq box10459_3_gram7_run (by decide +kernel)

private def box10459_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_3_gram6_right.bind (run row10459Orientation.signs 7 0xa0b8b052b271a074507471437043))).map Grid.toRows)
private def box10459_3_gram8_run0 : Option (Grid 12) := box10459_3_gram8_run0Rows.map Grid.ofRows
private theorem box10459_3_gram8_run0_eq : (box10459_3_gram6_right.bind (run row10459Orientation.signs 7 0xa0b8b052b271a074507471437043)) = box10459_3_gram8_run0 := by decide +kernel

private theorem box10459_3_gram8_run : box10459_3_gram6_right.bind (run row10459Orientation.signs 7 0xa0b8b052b271a074507471437043) = box10459_3_gram8_run0 :=
  box10459_3_gram8_run0_eq

def box10459_3_gram8 : Tree 12 := .close 7 0xa0b8b052b271a074507471437043
private theorem box10459_3_gram8_checked : box10459_3_gram8.checkToFrom row10459Orientation.signs (fun _ => false) box10459_3_gram6_right = true :=
  Tree.checkToFrom_close_eq box10459_3_gram8_run (by decide +kernel)

def box10459_3_gram6 : Tree 12 := .split 16 0x32404210213032404210b184b4a32130b3a8a840324042108143a04380434031 4 7 (-97094542779033) box10459_3_gram7 box10459_3_gram8
private theorem box10459_3_gram6_checked : box10459_3_gram6.checkToFrom row10459Orientation.signs (fun _ => false) box10459_3_gram4_right = true :=
  Tree.checkToFrom_split_eq box10459_3_gram6_run box10459_3_gram6_left_eq box10459_3_gram6_right_eq box10459_3_gram7_checked box10459_3_gram8_checked

def box10459_3_gram4 : Tree 12 := .split 2 0x705454a7 3 4 (67334091241363) box10459_3_gram5 box10459_3_gram6
private theorem box10459_3_gram4_checked : box10459_3_gram4.checkToFrom row10459Orientation.signs (fun _ => false) box10459_3_gram3_left = true :=
  Tree.checkToFrom_split_eq box10459_3_gram4_run box10459_3_gram4_left_eq box10459_3_gram4_right_eq box10459_3_gram5_checked box10459_3_gram6_checked

private def box10459_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_3_gram3_right.bind (run row10459Orientation.signs 21 0xa052a2b0ba80a0b8b0a8a0745074b052b271b7957495507471832170874095a754977495a97495747043))).map Grid.toRows)
private def box10459_3_gram9_run0 : Option (Grid 12) := box10459_3_gram9_run0Rows.map Grid.ofRows
private theorem box10459_3_gram9_run0_eq : (box10459_3_gram3_right.bind (run row10459Orientation.signs 21 0xa052a2b0ba80a0b8b0a8a0745074b052b271b7957495507471832170874095a754977495a97495747043)) = box10459_3_gram9_run0 := by decide +kernel

private theorem box10459_3_gram9_run : box10459_3_gram3_right.bind (run row10459Orientation.signs 21 0xa052a2b0ba80a0b8b0a8a0745074b052b271b7957495507471832170874095a754977495a97495747043) = box10459_3_gram9_run0 :=
  box10459_3_gram9_run0_eq

def box10459_3_gram9 : Tree 12 := .close 21 0xa052a2b0ba80a0b8b0a8a0745074b052b271b7957495507471832170874095a754977495a97495747043
private theorem box10459_3_gram9_checked : box10459_3_gram9.checkToFrom row10459Orientation.signs (fun _ => false) box10459_3_gram3_right = true :=
  Tree.checkToFrom_close_eq box10459_3_gram9_run (by decide +kernel)

def box10459_3_gram3 : Tree 12 := .split 17 0x803140314380b184b4a38143a04340314380b084a04140314380b4a3a18381434031 4 7 (-77739510720159) box10459_3_gram4 box10459_3_gram9
private theorem box10459_3_gram3_checked : box10459_3_gram3.checkToFrom row10459Orientation.signs (fun _ => false) box10459_3_gram2_left = true :=
  Tree.checkToFrom_split_eq box10459_3_gram3_run box10459_3_gram3_left_eq box10459_3_gram3_right_eq box10459_3_gram4_checked box10459_3_gram9_checked

private def box10459_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_3_gram2_right.bind (run row10459Orientation.signs 32 0xb483b342b43242314280b240824032402130b4204310b4a8b3a8b0a882b542a5a2b3b2a3a243a0438043b05242314031a8408540324021304310b3a8b2a3a243a04380435043823142314031a8403240823021304310539793a48143a0438043a041423140313240213043104210a183814340313270431070434031))).map Grid.toRows)
private def box10459_3_gram10_run0 : Option (Grid 12) := box10459_3_gram10_run0Rows.map Grid.ofRows
private theorem box10459_3_gram10_run0_eq : (box10459_3_gram2_right.bind (run row10459Orientation.signs 32 0xb483b342b43242314280b240824032402130b4204310b4a8b3a8b0a882b542a5a2b3b2a3a243a0438043b05242314031a8408540324021304310b3a8b2a3a243a04380435043823142314031a8403240823021304310539793a48143a0438043a041423140313240213043104210a183814340313270431070434031)) = box10459_3_gram10_run0 := by decide +kernel

private def box10459_3_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_3_gram10_run0.bind (run row10459Orientation.signs 30 0xb483b342b43242314280b240824032402130b4204310b4a8b3a8b0a882b542a5a2b3b2a3a243a0438043b05242314031a8408540324021304310b3a8))).map Grid.toRows)
private def box10459_3_gram10_run32 : Option (Grid 12) := box10459_3_gram10_run32Rows.map Grid.ofRows
private theorem box10459_3_gram10_run32_eq : (box10459_3_gram10_run0.bind (run row10459Orientation.signs 30 0xb483b342b43242314280b240824032402130b4204310b4a8b3a8b0a882b542a5a2b3b2a3a243a0438043b05242314031a8408540324021304310b3a8)) = box10459_3_gram10_run32 := by decide +kernel

private theorem box10459_3_gram10_run : box10459_3_gram2_right.bind (run row10459Orientation.signs 62 0xb483b342b43242314280b240824032402130b4204310b4a8b3a8b0a882b542a5a2b3b2a3a243a0438043b05242314031a8408540324021304310b3a8b2a3a243a04380435043823142314031a8403240823021304310539793a48143a0438043a041423140313240213043104210a183814340313270431070434031) = box10459_3_gram10_run32 :=
  run_from_eq row10459Orientation.signs 32 30 0xb483b342b43242314280b240824032402130b4204310b4a8b3a8b0a882b542a5a2b3b2a3a243a0438043b05242314031a8408540324021304310b3a8b2a3a243a04380435043823142314031a8403240823021304310539793a48143a0438043a041423140313240213043104210a183814340313270431070434031 box10459_3_gram10_run0_eq (box10459_3_gram10_run32_eq)

def box10459_3_gram10 : Tree 12 := .close 62 0xb483b342b43242314280b240824032402130b4204310b4a8b3a8b0a882b542a5a2b3b2a3a243a0438043b05242314031a8408540324021304310b3a8b2a3a243a04380435043823142314031a8403240823021304310539793a48143a0438043a041423140313240213043104210a183814340313270431070434031
private theorem box10459_3_gram10_checked : box10459_3_gram10.checkToFrom row10459Orientation.signs (fun _ => false) box10459_3_gram2_right = true :=
  Tree.checkToFrom_close_eq box10459_3_gram10_run (by decide +kernel)

def box10459_3_gram2 : Tree 12 := .split 17 0x431054a77495403143104031438054a7749540314380431054a774954031438054a7 3 4 (90148770763226) box10459_3_gram3 box10459_3_gram10
private theorem box10459_3_gram2_checked : box10459_3_gram2.checkToFrom row10459Orientation.signs (fun _ => false) box10459_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box10459_3_gram2_run box10459_3_gram2_left_eq box10459_3_gram2_right_eq box10459_3_gram3_checked box10459_3_gram10_checked

def box10459_3_gram0 : Tree 12 := .split 7 0xb0832130b3a842969276a0833270 4 7 (-116449574837906) box10459_3_gram1 box10459_3_gram2
private theorem box10459_3_gram0_checked : box10459_3_gram0.checkToFrom row10459Orientation.signs (fun _ => false) box10459_3_start = true :=
  Tree.checkToFrom_split_eq box10459_3_gram0_run box10459_3_gram0_left_eq box10459_3_gram0_right_eq box10459_3_gram1_checked box10459_3_gram2_checked

def box10459_3 : CoherenceTree 12 := .box box10459_3_gram0

theorem box10459_3_checked : box10459_3.withAngles row10459Pattern row10459Orientation.signs row10459Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10459Pattern) (s := row10459Orientation.signs) (cuts := row10459Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box10459_3_gram0)
    box10459_3_start_eq box10459_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
