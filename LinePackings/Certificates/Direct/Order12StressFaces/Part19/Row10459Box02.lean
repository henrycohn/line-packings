module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10459Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part19.Row10459Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10459 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10459_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10459Pattern row10459Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box10459_2_start : Option (Grid 12) := box10459_2_startRows.map Grid.ofRows
private theorem box10459_2_start_eq : (some (angleStart row10459Pattern row10459Cuts (204526754952379, 204896190859312))) = box10459_2_start := by decide +kernel

private def box10459_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_2_start.bind (run row10459Orientation.signs 7 0xb0832130b3a842969276a0833270))).map Grid.toRows)
private def box10459_2_gram0_run0 : Option (Grid 12) := box10459_2_gram0_run0Rows.map Grid.ofRows
private theorem box10459_2_gram0_run0_eq : (box10459_2_start.bind (run row10459Orientation.signs 7 0xb0832130b3a842969276a0833270)) = box10459_2_gram0_run0 := by decide +kernel

private theorem box10459_2_gram0_run : box10459_2_start.bind (run row10459Orientation.signs 7 0xb0832130b3a842969276a0833270) = box10459_2_gram0_run0 :=
  box10459_2_gram0_run0_eq

private def box10459_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_2_gram0_run0 0 0 4 7 (-116072246419036) false).map Grid.toRows)
private def box10459_2_gram0_left : Option (Grid 12) := box10459_2_gram0_leftRows.map Grid.ofRows
private theorem box10459_2_gram0_left_eq : splitChild? row10459Orientation.signs box10459_2_gram0_run0 0 0 4 7 (-116072246419036) false = box10459_2_gram0_left := by decide +kernel

private def box10459_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_2_gram0_run0 0 0 4 7 (-116072246419036) true).map Grid.toRows)
private def box10459_2_gram0_right : Option (Grid 12) := box10459_2_gram0_rightRows.map Grid.ofRows
private theorem box10459_2_gram0_right_eq : splitChild? row10459Orientation.signs box10459_2_gram0_run0 0 0 4 7 (-116072246419036) true = box10459_2_gram0_right := by decide +kernel

private def box10459_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_2_gram0_left.bind (run row10459Orientation.signs 4 0x75a454a774a554a7))).map Grid.toRows)
private def box10459_2_gram1_run0 : Option (Grid 12) := box10459_2_gram1_run0Rows.map Grid.ofRows
private theorem box10459_2_gram1_run0_eq : (box10459_2_gram0_left.bind (run row10459Orientation.signs 4 0x75a454a774a554a7)) = box10459_2_gram1_run0 := by decide +kernel

private theorem box10459_2_gram1_run : box10459_2_gram0_left.bind (run row10459Orientation.signs 4 0x75a454a774a554a7) = box10459_2_gram1_run0 :=
  box10459_2_gram1_run0_eq

def box10459_2_gram1 : Tree 12 := .close 4 0x75a454a774a554a7
private theorem box10459_2_gram1_checked : box10459_2_gram1.checkToFrom row10459Orientation.signs (fun _ => false) box10459_2_gram0_left = true :=
  Tree.checkToFrom_close_eq box10459_2_gram1_run (by decide +kernel)

private def box10459_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_2_gram0_right.bind (run row10459Orientation.signs 20 0x431054a7749540314380431040314380431054a774954031431054a7749540314380549740314380))).map Grid.toRows)
private def box10459_2_gram2_run0 : Option (Grid 12) := box10459_2_gram2_run0Rows.map Grid.ofRows
private theorem box10459_2_gram2_run0_eq : (box10459_2_gram0_right.bind (run row10459Orientation.signs 20 0x431054a7749540314380431040314380431054a774954031431054a7749540314380549740314380)) = box10459_2_gram2_run0 := by decide +kernel

private theorem box10459_2_gram2_run : box10459_2_gram0_right.bind (run row10459Orientation.signs 20 0x431054a7749540314380431040314380431054a774954031431054a7749540314380549740314380) = box10459_2_gram2_run0 :=
  box10459_2_gram2_run0_eq

private def box10459_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_2_gram2_run0 0 0 3 4 (89281067433161) false).map Grid.toRows)
private def box10459_2_gram2_left : Option (Grid 12) := box10459_2_gram2_leftRows.map Grid.ofRows
private theorem box10459_2_gram2_left_eq : splitChild? row10459Orientation.signs box10459_2_gram2_run0 0 0 3 4 (89281067433161) false = box10459_2_gram2_left := by decide +kernel

private def box10459_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_2_gram2_run0 0 0 3 4 (89281067433161) true).map Grid.toRows)
private def box10459_2_gram2_right : Option (Grid 12) := box10459_2_gram2_rightRows.map Grid.ofRows
private theorem box10459_2_gram2_right_eq : splitChild? row10459Orientation.signs box10459_2_gram2_run0 0 0 3 4 (89281067433161) true = box10459_2_gram2_right := by decide +kernel

private def box10459_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_2_gram2_left.bind (run row10459Orientation.signs 9 0xa043a0414380b184b084b4a3a18381434031))).map Grid.toRows)
private def box10459_2_gram3_run0 : Option (Grid 12) := box10459_2_gram3_run0Rows.map Grid.ofRows
private theorem box10459_2_gram3_run0_eq : (box10459_2_gram2_left.bind (run row10459Orientation.signs 9 0xa043a0414380b184b084b4a3a18381434031)) = box10459_2_gram3_run0 := by decide +kernel

private theorem box10459_2_gram3_run : box10459_2_gram2_left.bind (run row10459Orientation.signs 9 0xa043a0414380b184b084b4a3a18381434031) = box10459_2_gram3_run0 :=
  box10459_2_gram3_run0_eq

private def box10459_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_2_gram3_run0 0 0 4 7 (-77213997558357) false).map Grid.toRows)
private def box10459_2_gram3_left : Option (Grid 12) := box10459_2_gram3_leftRows.map Grid.ofRows
private theorem box10459_2_gram3_left_eq : splitChild? row10459Orientation.signs box10459_2_gram3_run0 0 0 4 7 (-77213997558357) false = box10459_2_gram3_left := by decide +kernel

private def box10459_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_2_gram3_run0 0 0 4 7 (-77213997558357) true).map Grid.toRows)
private def box10459_2_gram3_right : Option (Grid 12) := box10459_2_gram3_rightRows.map Grid.ofRows
private theorem box10459_2_gram3_right_eq : splitChild? row10459Orientation.signs box10459_2_gram3_run0 0 0 4 7 (-77213997558357) true = box10459_2_gram3_right := by decide +kernel

private def box10459_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_2_gram3_left.bind (run row10459Orientation.signs 2 0x705454a7))).map Grid.toRows)
private def box10459_2_gram4_run0 : Option (Grid 12) := box10459_2_gram4_run0Rows.map Grid.ofRows
private theorem box10459_2_gram4_run0_eq : (box10459_2_gram3_left.bind (run row10459Orientation.signs 2 0x705454a7)) = box10459_2_gram4_run0 := by decide +kernel

private theorem box10459_2_gram4_run : box10459_2_gram3_left.bind (run row10459Orientation.signs 2 0x705454a7) = box10459_2_gram4_run0 :=
  box10459_2_gram4_run0_eq

private def box10459_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_2_gram4_run0 0 0 3 4 (66536289959070) false).map Grid.toRows)
private def box10459_2_gram4_left : Option (Grid 12) := box10459_2_gram4_leftRows.map Grid.ofRows
private theorem box10459_2_gram4_left_eq : splitChild? row10459Orientation.signs box10459_2_gram4_run0 0 0 3 4 (66536289959070) false = box10459_2_gram4_left := by decide +kernel

private def box10459_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_2_gram4_run0 0 0 3 4 (66536289959070) true).map Grid.toRows)
private def box10459_2_gram4_right : Option (Grid 12) := box10459_2_gram4_rightRows.map Grid.ofRows
private theorem box10459_2_gram4_right_eq : splitChild? row10459Orientation.signs box10459_2_gram4_run0 0 0 3 4 (66536289959070) true = box10459_2_gram4_right := by decide +kernel

private def box10459_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_2_gram4_left.bind (run row10459Orientation.signs 12 0xa0b8b052b2712170b1845074b4a3708340838743a0437043))).map Grid.toRows)
private def box10459_2_gram5_run0 : Option (Grid 12) := box10459_2_gram5_run0Rows.map Grid.ofRows
private theorem box10459_2_gram5_run0_eq : (box10459_2_gram4_left.bind (run row10459Orientation.signs 12 0xa0b8b052b2712170b1845074b4a3708340838743a0437043)) = box10459_2_gram5_run0 := by decide +kernel

private theorem box10459_2_gram5_run : box10459_2_gram4_left.bind (run row10459Orientation.signs 12 0xa0b8b052b2712170b1845074b4a3708340838743a0437043) = box10459_2_gram5_run0 :=
  box10459_2_gram5_run0_eq

def box10459_2_gram5 : Tree 12 := .close 12 0xa0b8b052b2712170b1845074b4a3708340838743a0437043
private theorem box10459_2_gram5_checked : box10459_2_gram5.checkToFrom row10459Orientation.signs (fun _ => false) box10459_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box10459_2_gram5_run (by decide +kernel)

private def box10459_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_2_gram4_right.bind (run row10459Orientation.signs 12 0x32404210213032404210b3a8a840b184b4a3a04380434031))).map Grid.toRows)
private def box10459_2_gram6_run0 : Option (Grid 12) := box10459_2_gram6_run0Rows.map Grid.ofRows
private theorem box10459_2_gram6_run0_eq : (box10459_2_gram4_right.bind (run row10459Orientation.signs 12 0x32404210213032404210b3a8a840b184b4a3a04380434031)) = box10459_2_gram6_run0 := by decide +kernel

private theorem box10459_2_gram6_run : box10459_2_gram4_right.bind (run row10459Orientation.signs 12 0x32404210213032404210b3a8a840b184b4a3a04380434031) = box10459_2_gram6_run0 :=
  box10459_2_gram6_run0_eq

private def box10459_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_2_gram6_run0 0 0 4 7 (-96643121988697) false).map Grid.toRows)
private def box10459_2_gram6_left : Option (Grid 12) := box10459_2_gram6_leftRows.map Grid.ofRows
private theorem box10459_2_gram6_left_eq : splitChild? row10459Orientation.signs box10459_2_gram6_run0 0 0 4 7 (-96643121988697) false = box10459_2_gram6_left := by decide +kernel

private def box10459_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10459Orientation.signs box10459_2_gram6_run0 0 0 4 7 (-96643121988697) true).map Grid.toRows)
private def box10459_2_gram6_right : Option (Grid 12) := box10459_2_gram6_rightRows.map Grid.ofRows
private theorem box10459_2_gram6_right_eq : splitChild? row10459Orientation.signs box10459_2_gram6_run0 0 0 4 7 (-96643121988697) true = box10459_2_gram6_right := by decide +kernel

private def box10459_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_2_gram6_left.bind (run row10459Orientation.signs 32 0x219792b6b29692a572a591a4a974a174a254a2b3b2a342a371434231a2802130321054a72187b29682b574a5a2548254b9a3b271927142318540324054a793a491a4a974a17450744273b743874370432130))).map Grid.toRows)
private def box10459_2_gram7_run0 : Option (Grid 12) := box10459_2_gram7_run0Rows.map Grid.ofRows
private theorem box10459_2_gram7_run0_eq : (box10459_2_gram6_left.bind (run row10459Orientation.signs 32 0x219792b6b29692a572a591a4a974a174a254a2b3b2a342a371434231a2802130321054a72187b29682b574a5a2548254b9a3b271927142318540324054a793a491a4a974a17450744273b743874370432130)) = box10459_2_gram7_run0 := by decide +kernel

private def box10459_2_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_2_gram7_run0.bind (run row10459Orientation.signs 9 0x219792b6b29692a572a591a4a974a174a254))).map Grid.toRows)
private def box10459_2_gram7_run32 : Option (Grid 12) := box10459_2_gram7_run32Rows.map Grid.ofRows
private theorem box10459_2_gram7_run32_eq : (box10459_2_gram7_run0.bind (run row10459Orientation.signs 9 0x219792b6b29692a572a591a4a974a174a254)) = box10459_2_gram7_run32 := by decide +kernel

private theorem box10459_2_gram7_run : box10459_2_gram6_left.bind (run row10459Orientation.signs 41 0x219792b6b29692a572a591a4a974a174a254a2b3b2a342a371434231a2802130321054a72187b29682b574a5a2548254b9a3b271927142318540324054a793a491a4a974a17450744273b743874370432130) = box10459_2_gram7_run32 :=
  run_from_eq row10459Orientation.signs 32 9 0x219792b6b29692a572a591a4a974a174a254a2b3b2a342a371434231a2802130321054a72187b29682b574a5a2548254b9a3b271927142318540324054a793a491a4a974a17450744273b743874370432130 box10459_2_gram7_run0_eq (box10459_2_gram7_run32_eq)

def box10459_2_gram7 : Tree 12 := .close 41 0x219792b6b29692a572a591a4a974a174a254a2b3b2a342a371434231a2802130321054a72187b29682b574a5a2548254b9a3b271927142318540324054a793a491a4a974a17450744273b743874370432130
private theorem box10459_2_gram7_checked : box10459_2_gram7.checkToFrom row10459Orientation.signs (fun _ => false) box10459_2_gram6_left = true :=
  Tree.checkToFrom_close_eq box10459_2_gram7_run (by decide +kernel)

private def box10459_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_2_gram6_right.bind (run row10459Orientation.signs 6 0xa0b8b052b271507471437043))).map Grid.toRows)
private def box10459_2_gram8_run0 : Option (Grid 12) := box10459_2_gram8_run0Rows.map Grid.ofRows
private theorem box10459_2_gram8_run0_eq : (box10459_2_gram6_right.bind (run row10459Orientation.signs 6 0xa0b8b052b271507471437043)) = box10459_2_gram8_run0 := by decide +kernel

private theorem box10459_2_gram8_run : box10459_2_gram6_right.bind (run row10459Orientation.signs 6 0xa0b8b052b271507471437043) = box10459_2_gram8_run0 :=
  box10459_2_gram8_run0_eq

def box10459_2_gram8 : Tree 12 := .close 6 0xa0b8b052b271507471437043
private theorem box10459_2_gram8_checked : box10459_2_gram8.checkToFrom row10459Orientation.signs (fun _ => false) box10459_2_gram6_right = true :=
  Tree.checkToFrom_close_eq box10459_2_gram8_run (by decide +kernel)

def box10459_2_gram6 : Tree 12 := .split 12 0x32404210213032404210b3a8a840b184b4a3a04380434031 4 7 (-96643121988697) box10459_2_gram7 box10459_2_gram8
private theorem box10459_2_gram6_checked : box10459_2_gram6.checkToFrom row10459Orientation.signs (fun _ => false) box10459_2_gram4_right = true :=
  Tree.checkToFrom_split_eq box10459_2_gram6_run box10459_2_gram6_left_eq box10459_2_gram6_right_eq box10459_2_gram7_checked box10459_2_gram8_checked

def box10459_2_gram4 : Tree 12 := .split 2 0x705454a7 3 4 (66536289959070) box10459_2_gram5 box10459_2_gram6
private theorem box10459_2_gram4_checked : box10459_2_gram4.checkToFrom row10459Orientation.signs (fun _ => false) box10459_2_gram3_left = true :=
  Tree.checkToFrom_split_eq box10459_2_gram4_run box10459_2_gram4_left_eq box10459_2_gram4_right_eq box10459_2_gram5_checked box10459_2_gram6_checked

private def box10459_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_2_gram3_right.bind (run row10459Orientation.signs 17 0xba80a84080baa0b8a074b052b271b79574955074217095a754977495a97495747043))).map Grid.toRows)
private def box10459_2_gram9_run0 : Option (Grid 12) := box10459_2_gram9_run0Rows.map Grid.ofRows
private theorem box10459_2_gram9_run0_eq : (box10459_2_gram3_right.bind (run row10459Orientation.signs 17 0xba80a84080baa0b8a074b052b271b79574955074217095a754977495a97495747043)) = box10459_2_gram9_run0 := by decide +kernel

private theorem box10459_2_gram9_run : box10459_2_gram3_right.bind (run row10459Orientation.signs 17 0xba80a84080baa0b8a074b052b271b79574955074217095a754977495a97495747043) = box10459_2_gram9_run0 :=
  box10459_2_gram9_run0_eq

def box10459_2_gram9 : Tree 12 := .close 17 0xba80a84080baa0b8a074b052b271b79574955074217095a754977495a97495747043
private theorem box10459_2_gram9_checked : box10459_2_gram9.checkToFrom row10459Orientation.signs (fun _ => false) box10459_2_gram3_right = true :=
  Tree.checkToFrom_close_eq box10459_2_gram9_run (by decide +kernel)

def box10459_2_gram3 : Tree 12 := .split 9 0xa043a0414380b184b084b4a3a18381434031 4 7 (-77213997558357) box10459_2_gram4 box10459_2_gram9
private theorem box10459_2_gram3_checked : box10459_2_gram3.checkToFrom row10459Orientation.signs (fun _ => false) box10459_2_gram2_left = true :=
  Tree.checkToFrom_split_eq box10459_2_gram3_run box10459_2_gram3_left_eq box10459_2_gram3_right_eq box10459_2_gram4_checked box10459_2_gram9_checked

private def box10459_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_2_gram2_right.bind (run row10459Orientation.signs 32 0xb052b0425042423142b04280b24082402130b420b4a8b0a882b542a5a2b3b2a3a243a0438043b052823142314031a8408540324021304310b3a8b2a3a243a0438043504342314031a8403240823021304310539793a4a0438043a041423140313240213043104210a183814340313270431070434031))).map Grid.toRows)
private def box10459_2_gram10_run0 : Option (Grid 12) := box10459_2_gram10_run0Rows.map Grid.ofRows
private theorem box10459_2_gram10_run0_eq : (box10459_2_gram2_right.bind (run row10459Orientation.signs 32 0xb052b0425042423142b04280b24082402130b420b4a8b0a882b542a5a2b3b2a3a243a0438043b052823142314031a8408540324021304310b3a8b2a3a243a0438043504342314031a8403240823021304310539793a4a0438043a041423140313240213043104210a183814340313270431070434031)) = box10459_2_gram10_run0 := by decide +kernel

private def box10459_2_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10459_2_gram10_run0.bind (run row10459Orientation.signs 27 0xb052b0425042423142b04280b24082402130b420b4a8b0a882b542a5a2b3b2a3a243a0438043b052823142314031a840854032402130))).map Grid.toRows)
private def box10459_2_gram10_run32 : Option (Grid 12) := box10459_2_gram10_run32Rows.map Grid.ofRows
private theorem box10459_2_gram10_run32_eq : (box10459_2_gram10_run0.bind (run row10459Orientation.signs 27 0xb052b0425042423142b04280b24082402130b420b4a8b0a882b542a5a2b3b2a3a243a0438043b052823142314031a840854032402130)) = box10459_2_gram10_run32 := by decide +kernel

private theorem box10459_2_gram10_run : box10459_2_gram2_right.bind (run row10459Orientation.signs 59 0xb052b0425042423142b04280b24082402130b420b4a8b0a882b542a5a2b3b2a3a243a0438043b052823142314031a8408540324021304310b3a8b2a3a243a0438043504342314031a8403240823021304310539793a4a0438043a041423140313240213043104210a183814340313270431070434031) = box10459_2_gram10_run32 :=
  run_from_eq row10459Orientation.signs 32 27 0xb052b0425042423142b04280b24082402130b420b4a8b0a882b542a5a2b3b2a3a243a0438043b052823142314031a8408540324021304310b3a8b2a3a243a0438043504342314031a8403240823021304310539793a4a0438043a041423140313240213043104210a183814340313270431070434031 box10459_2_gram10_run0_eq (box10459_2_gram10_run32_eq)

def box10459_2_gram10 : Tree 12 := .close 59 0xb052b0425042423142b04280b24082402130b420b4a8b0a882b542a5a2b3b2a3a243a0438043b052823142314031a8408540324021304310b3a8b2a3a243a0438043504342314031a8403240823021304310539793a4a0438043a041423140313240213043104210a183814340313270431070434031
private theorem box10459_2_gram10_checked : box10459_2_gram10.checkToFrom row10459Orientation.signs (fun _ => false) box10459_2_gram2_right = true :=
  Tree.checkToFrom_close_eq box10459_2_gram10_run (by decide +kernel)

def box10459_2_gram2 : Tree 12 := .split 20 0x431054a7749540314380431040314380431054a774954031431054a7749540314380549740314380 3 4 (89281067433161) box10459_2_gram3 box10459_2_gram10
private theorem box10459_2_gram2_checked : box10459_2_gram2.checkToFrom row10459Orientation.signs (fun _ => false) box10459_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box10459_2_gram2_run box10459_2_gram2_left_eq box10459_2_gram2_right_eq box10459_2_gram3_checked box10459_2_gram10_checked

def box10459_2_gram0 : Tree 12 := .split 7 0xb0832130b3a842969276a0833270 4 7 (-116072246419036) box10459_2_gram1 box10459_2_gram2
private theorem box10459_2_gram0_checked : box10459_2_gram0.checkToFrom row10459Orientation.signs (fun _ => false) box10459_2_start = true :=
  Tree.checkToFrom_split_eq box10459_2_gram0_run box10459_2_gram0_left_eq box10459_2_gram0_right_eq box10459_2_gram1_checked box10459_2_gram2_checked

def box10459_2 : CoherenceTree 12 := .box box10459_2_gram0

theorem box10459_2_checked : box10459_2.withAngles row10459Pattern row10459Orientation.signs row10459Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10459Pattern) (s := row10459Orientation.signs) (cuts := row10459Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box10459_2_gram0)
    box10459_2_start_eq box10459_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
