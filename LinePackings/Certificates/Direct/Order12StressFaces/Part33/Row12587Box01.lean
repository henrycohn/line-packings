module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12587Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12587Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12587 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12587_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12587Pattern row12587Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box12587_1_start : Option (Grid 12) := box12587_1_startRows.map Grid.ofRows
private theorem box12587_1_start_eq : (some (angleStart row12587Pattern row12587Cuts (204157319045446, 204526754952379))) = box12587_1_start := by decide +kernel

private def box12587_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_1_start.bind (run row12587Orientation.signs 8 0x65a24381321042a57495a26521303210))).map Grid.toRows)
private def box12587_1_gram0_run0 : Option (Grid 12) := box12587_1_gram0_run0Rows.map Grid.ofRows
private theorem box12587_1_gram0_run0_eq : (box12587_1_start.bind (run row12587Orientation.signs 8 0x65a24381321042a57495a26521303210)) = box12587_1_gram0_run0 := by decide +kernel

private theorem box12587_1_gram0_run : box12587_1_start.bind (run row12587Orientation.signs 8 0x65a24381321042a57495a26521303210) = box12587_1_gram0_run0 :=
  box12587_1_gram0_run0_eq

private def box12587_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_1_gram0_run0 0 0 3 10 (-112343550473023) false).map Grid.toRows)
private def box12587_1_gram0_left : Option (Grid 12) := box12587_1_gram0_leftRows.map Grid.ofRows
private theorem box12587_1_gram0_left_eq : splitChild? row12587Orientation.signs box12587_1_gram0_run0 0 0 3 10 (-112343550473023) false = box12587_1_gram0_left := by decide +kernel

private def box12587_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_1_gram0_run0 0 0 3 10 (-112343550473023) true).map Grid.toRows)
private def box12587_1_gram0_right : Option (Grid 12) := box12587_1_gram0_rightRows.map Grid.ofRows
private theorem box12587_1_gram0_right_eq : splitChild? row12587Orientation.signs box12587_1_gram0_run0 0 0 3 10 (-112343550473023) true = box12587_1_gram0_right := by decide +kernel

private def box12587_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_1_gram0_left.bind (run row12587Orientation.signs 2 0x96baa943))).map Grid.toRows)
private def box12587_1_gram1_run0 : Option (Grid 12) := box12587_1_gram1_run0Rows.map Grid.ofRows
private theorem box12587_1_gram1_run0_eq : (box12587_1_gram0_left.bind (run row12587Orientation.signs 2 0x96baa943)) = box12587_1_gram1_run0 := by decide +kernel

private theorem box12587_1_gram1_run : box12587_1_gram0_left.bind (run row12587Orientation.signs 2 0x96baa943) = box12587_1_gram1_run0 :=
  box12587_1_gram1_run0_eq

private def box12587_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_1_gram1_run0 0 0 3 4 (75155462880132) false).map Grid.toRows)
private def box12587_1_gram1_left : Option (Grid 12) := box12587_1_gram1_leftRows.map Grid.ofRows
private theorem box12587_1_gram1_left_eq : splitChild? row12587Orientation.signs box12587_1_gram1_run0 0 0 3 4 (75155462880132) false = box12587_1_gram1_left := by decide +kernel

private def box12587_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_1_gram1_run0 0 0 3 4 (75155462880132) true).map Grid.toRows)
private def box12587_1_gram1_right : Option (Grid 12) := box12587_1_gram1_rightRows.map Grid.ofRows
private theorem box12587_1_gram1_right_eq : splitChild? row12587Orientation.signs box12587_1_gram1_run0 0 0 3 4 (75155462880132) true = box12587_1_gram1_right := by decide +kernel

private def box12587_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_1_gram1_left.bind (run row12587Orientation.signs 4 0x2130324081434031))).map Grid.toRows)
private def box12587_1_gram2_run0 : Option (Grid 12) := box12587_1_gram2_run0Rows.map Grid.ofRows
private theorem box12587_1_gram2_run0_eq : (box12587_1_gram1_left.bind (run row12587Orientation.signs 4 0x2130324081434031)) = box12587_1_gram2_run0 := by decide +kernel

private theorem box12587_1_gram2_run : box12587_1_gram1_left.bind (run row12587Orientation.signs 4 0x2130324081434031) = box12587_1_gram2_run0 :=
  box12587_1_gram2_run0_eq

private def box12587_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_1_gram2_run0 0 0 3 10 (-158435152712701) false).map Grid.toRows)
private def box12587_1_gram2_left : Option (Grid 12) := box12587_1_gram2_leftRows.map Grid.ofRows
private theorem box12587_1_gram2_left_eq : splitChild? row12587Orientation.signs box12587_1_gram2_run0 0 0 3 10 (-158435152712701) false = box12587_1_gram2_left := by decide +kernel

private def box12587_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_1_gram2_run0 0 0 3 10 (-158435152712701) true).map Grid.toRows)
private def box12587_1_gram2_right : Option (Grid 12) := box12587_1_gram2_rightRows.map Grid.ofRows
private theorem box12587_1_gram2_right_eq : splitChild? row12587Orientation.signs box12587_1_gram2_run0 0 0 3 10 (-158435152712701) true = box12587_1_gram2_right := by decide +kernel

private def box12587_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_1_gram2_left.bind (run row12587Orientation.signs 13 0x64a542a5a26565a2a26565978173a073708196ba91a787a3a943))).map Grid.toRows)
private def box12587_1_gram3_run0 : Option (Grid 12) := box12587_1_gram3_run0Rows.map Grid.ofRows
private theorem box12587_1_gram3_run0_eq : (box12587_1_gram2_left.bind (run row12587Orientation.signs 13 0x64a542a5a26565a2a26565978173a073708196ba91a787a3a943)) = box12587_1_gram3_run0 := by decide +kernel

private theorem box12587_1_gram3_run : box12587_1_gram2_left.bind (run row12587Orientation.signs 13 0x64a542a5a26565a2a26565978173a073708196ba91a787a3a943) = box12587_1_gram3_run0 :=
  box12587_1_gram3_run0_eq

private def box12587_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_1_gram3_run0 0 0 3 4 (44918098554886) false).map Grid.toRows)
private def box12587_1_gram3_left : Option (Grid 12) := box12587_1_gram3_leftRows.map Grid.ofRows
private theorem box12587_1_gram3_left_eq : splitChild? row12587Orientation.signs box12587_1_gram3_run0 0 0 3 4 (44918098554886) false = box12587_1_gram3_left := by decide +kernel

private def box12587_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_1_gram3_run0 0 0 3 4 (44918098554886) true).map Grid.toRows)
private def box12587_1_gram3_right : Option (Grid 12) := box12587_1_gram3_rightRows.map Grid.ofRows
private theorem box12587_1_gram3_right_eq : splitChild? row12587Orientation.signs box12587_1_gram3_run0 0 0 3 4 (44918098554886) true = box12587_1_gram3_right := by decide +kernel

private def box12587_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_1_gram3_left.bind (run row12587Orientation.signs 6 0x7081b3987183984381434031))).map Grid.toRows)
private def box12587_1_gram4_run0 : Option (Grid 12) := box12587_1_gram4_run0Rows.map Grid.ofRows
private theorem box12587_1_gram4_run0_eq : (box12587_1_gram3_left.bind (run row12587Orientation.signs 6 0x7081b3987183984381434031)) = box12587_1_gram4_run0 := by decide +kernel

private theorem box12587_1_gram4_run : box12587_1_gram3_left.bind (run row12587Orientation.signs 6 0x7081b3987183984381434031) = box12587_1_gram4_run0 :=
  box12587_1_gram4_run0_eq

private def box12587_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_1_gram4_run0 0 0 3 10 (-181480953832540) false).map Grid.toRows)
private def box12587_1_gram4_left : Option (Grid 12) := box12587_1_gram4_leftRows.map Grid.ofRows
private theorem box12587_1_gram4_left_eq : splitChild? row12587Orientation.signs box12587_1_gram4_run0 0 0 3 10 (-181480953832540) false = box12587_1_gram4_left := by decide +kernel

private def box12587_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_1_gram4_run0 0 0 3 10 (-181480953832540) true).map Grid.toRows)
private def box12587_1_gram4_right : Option (Grid 12) := box12587_1_gram4_rightRows.map Grid.ofRows
private theorem box12587_1_gram4_right_eq : splitChild? row12587Orientation.signs box12587_1_gram4_run0 0 0 3 10 (-181480953832540) true = box12587_1_gram4_right := by decide +kernel

private def box12587_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_1_gram4_left.bind (run row12587Orientation.signs 19 0x306263526052324053a8659796a495a450a4857487a384a374a364a340a3a073a94370a1a031))).map Grid.toRows)
private def box12587_1_gram5_run0 : Option (Grid 12) := box12587_1_gram5_run0Rows.map Grid.ofRows
private theorem box12587_1_gram5_run0_eq : (box12587_1_gram4_left.bind (run row12587Orientation.signs 19 0x306263526052324053a8659796a495a450a4857487a384a374a364a340a3a073a94370a1a031)) = box12587_1_gram5_run0 := by decide +kernel

private theorem box12587_1_gram5_run : box12587_1_gram4_left.bind (run row12587Orientation.signs 19 0x306263526052324053a8659796a495a450a4857487a384a374a364a340a3a073a94370a1a031) = box12587_1_gram5_run0 :=
  box12587_1_gram5_run0_eq

def box12587_1_gram5 : Tree 12 := .close 19 0x306263526052324053a8659796a495a450a4857487a384a374a364a340a3a073a94370a1a031
private theorem box12587_1_gram5_checked : box12587_1_gram5.checkToFrom row12587Orientation.signs (fun _ => false) box12587_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box12587_1_gram5_run (by decide +kernel)

private def box12587_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_1_gram4_right.bind (run row12587Orientation.signs 21 0x643063a7649396a163a1a67161a0612064b961a7b4937183a07391436052708193a750a487a3a073a043))).map Grid.toRows)
private def box12587_1_gram6_run0 : Option (Grid 12) := box12587_1_gram6_run0Rows.map Grid.ofRows
private theorem box12587_1_gram6_run0_eq : (box12587_1_gram4_right.bind (run row12587Orientation.signs 21 0x643063a7649396a163a1a67161a0612064b961a7b4937183a07391436052708193a750a487a3a073a043)) = box12587_1_gram6_run0 := by decide +kernel

private theorem box12587_1_gram6_run : box12587_1_gram4_right.bind (run row12587Orientation.signs 21 0x643063a7649396a163a1a67161a0612064b961a7b4937183a07391436052708193a750a487a3a073a043) = box12587_1_gram6_run0 :=
  box12587_1_gram6_run0_eq

def box12587_1_gram6 : Tree 12 := .close 21 0x643063a7649396a163a1a67161a0612064b961a7b4937183a07391436052708193a750a487a3a073a043
private theorem box12587_1_gram6_checked : box12587_1_gram6.checkToFrom row12587Orientation.signs (fun _ => false) box12587_1_gram4_right = true :=
  Tree.checkToFrom_close_eq box12587_1_gram6_run (by decide +kernel)

def box12587_1_gram4 : Tree 12 := .split 6 0x7081b3987183984381434031 3 10 (-181480953832540) box12587_1_gram5 box12587_1_gram6
private theorem box12587_1_gram4_checked : box12587_1_gram4.checkToFrom row12587Orientation.signs (fun _ => false) box12587_1_gram3_left = true :=
  Tree.checkToFrom_split_eq box12587_1_gram4_run box12587_1_gram4_left_eq box12587_1_gram4_right_eq box12587_1_gram5_checked box12587_1_gram6_checked

private def box12587_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_1_gram3_right.bind (run row12587Orientation.signs 2 0xa0434031))).map Grid.toRows)
private def box12587_1_gram7_run0 : Option (Grid 12) := box12587_1_gram7_run0Rows.map Grid.ofRows
private theorem box12587_1_gram7_run0_eq : (box12587_1_gram3_right.bind (run row12587Orientation.signs 2 0xa0434031)) = box12587_1_gram7_run0 := by decide +kernel

private theorem box12587_1_gram7_run : box12587_1_gram3_right.bind (run row12587Orientation.signs 2 0xa0434031) = box12587_1_gram7_run0 :=
  box12587_1_gram7_run0_eq

def box12587_1_gram7 : Tree 12 := .close 2 0xa0434031
private theorem box12587_1_gram7_checked : box12587_1_gram7.checkToFrom row12587Orientation.signs (fun _ => false) box12587_1_gram3_right = true :=
  Tree.checkToFrom_close_eq box12587_1_gram7_run (by decide +kernel)

def box12587_1_gram3 : Tree 12 := .split 13 0x64a542a5a26565a2a26565978173a073708196ba91a787a3a943 3 4 (44918098554886) box12587_1_gram4 box12587_1_gram7
private theorem box12587_1_gram3_checked : box12587_1_gram3.checkToFrom row12587Orientation.signs (fun _ => false) box12587_1_gram2_left = true :=
  Tree.checkToFrom_split_eq box12587_1_gram3_run box12587_1_gram3_left_eq box12587_1_gram3_right_eq box12587_1_gram4_checked box12587_1_gram7_checked

private def box12587_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_1_gram2_right.bind (run row12587Orientation.signs 4 0xa073708163a787a3))).map Grid.toRows)
private def box12587_1_gram8_run0 : Option (Grid 12) := box12587_1_gram8_run0Rows.map Grid.ofRows
private theorem box12587_1_gram8_run0_eq : (box12587_1_gram2_right.bind (run row12587Orientation.signs 4 0xa073708163a787a3)) = box12587_1_gram8_run0 := by decide +kernel

private theorem box12587_1_gram8_run : box12587_1_gram2_right.bind (run row12587Orientation.signs 4 0xa073708163a787a3) = box12587_1_gram8_run0 :=
  box12587_1_gram8_run0_eq

private def box12587_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_1_gram8_run0 0 0 3 4 (44918098554886) false).map Grid.toRows)
private def box12587_1_gram8_left : Option (Grid 12) := box12587_1_gram8_leftRows.map Grid.ofRows
private theorem box12587_1_gram8_left_eq : splitChild? row12587Orientation.signs box12587_1_gram8_run0 0 0 3 4 (44918098554886) false = box12587_1_gram8_left := by decide +kernel

private def box12587_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_1_gram8_run0 0 0 3 4 (44918098554886) true).map Grid.toRows)
private def box12587_1_gram8_right : Option (Grid 12) := box12587_1_gram8_rightRows.map Grid.ofRows
private theorem box12587_1_gram8_right_eq : splitChild? row12587Orientation.signs box12587_1_gram8_run0 0 0 3 4 (44918098554886) true = box12587_1_gram8_right := by decide +kernel

private def box12587_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_1_gram8_left.bind (run row12587Orientation.signs 6 0x21305362324063a881434031))).map Grid.toRows)
private def box12587_1_gram9_run0 : Option (Grid 12) := box12587_1_gram9_run0Rows.map Grid.ofRows
private theorem box12587_1_gram9_run0_eq : (box12587_1_gram8_left.bind (run row12587Orientation.signs 6 0x21305362324063a881434031)) = box12587_1_gram9_run0 := by decide +kernel

private theorem box12587_1_gram9_run : box12587_1_gram8_left.bind (run row12587Orientation.signs 6 0x21305362324063a881434031) = box12587_1_gram9_run0 :=
  box12587_1_gram9_run0_eq

private def box12587_1_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_1_gram9_run0 0 0 3 10 (-135389351592862) false).map Grid.toRows)
private def box12587_1_gram9_left : Option (Grid 12) := box12587_1_gram9_leftRows.map Grid.ofRows
private theorem box12587_1_gram9_left_eq : splitChild? row12587Orientation.signs box12587_1_gram9_run0 0 0 3 10 (-135389351592862) false = box12587_1_gram9_left := by decide +kernel

private def box12587_1_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_1_gram9_run0 0 0 3 10 (-135389351592862) true).map Grid.toRows)
private def box12587_1_gram9_right : Option (Grid 12) := box12587_1_gram9_rightRows.map Grid.ofRows
private theorem box12587_1_gram9_right_eq : splitChild? row12587Orientation.signs box12587_1_gram9_run0 0 0 3 10 (-135389351592862) true = box12587_1_gram9_right := by decide +kernel

private def box12587_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_1_gram9_left.bind (run row12587Orientation.signs 32 0x643063206497605296a161a03240659764a542a5a265605296a160a1612050a4a0736052708161a750a4a983748371838173a0739143708193a76597968787a3a943a043))).map Grid.toRows)
private def box12587_1_gram10_run0 : Option (Grid 12) := box12587_1_gram10_run0Rows.map Grid.ofRows
private theorem box12587_1_gram10_run0_eq : (box12587_1_gram9_left.bind (run row12587Orientation.signs 32 0x643063206497605296a161a03240659764a542a5a265605296a160a1612050a4a0736052708161a750a4a983748371838173a0739143708193a76597968787a3a943a043)) = box12587_1_gram10_run0 := by decide +kernel

private def box12587_1_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_1_gram10_run0.bind (run row12587Orientation.signs 2 0x64306320))).map Grid.toRows)
private def box12587_1_gram10_run32 : Option (Grid 12) := box12587_1_gram10_run32Rows.map Grid.ofRows
private theorem box12587_1_gram10_run32_eq : (box12587_1_gram10_run0.bind (run row12587Orientation.signs 2 0x64306320)) = box12587_1_gram10_run32 := by decide +kernel

private theorem box12587_1_gram10_run : box12587_1_gram9_left.bind (run row12587Orientation.signs 34 0x643063206497605296a161a03240659764a542a5a265605296a160a1612050a4a0736052708161a750a4a983748371838173a0739143708193a76597968787a3a943a043) = box12587_1_gram10_run32 :=
  run_from_eq row12587Orientation.signs 32 2 0x643063206497605296a161a03240659764a542a5a265605296a160a1612050a4a0736052708161a750a4a983748371838173a0739143708193a76597968787a3a943a043 box12587_1_gram10_run0_eq (box12587_1_gram10_run32_eq)

def box12587_1_gram10 : Tree 12 := .close 34 0x643063206497605296a161a03240659764a542a5a265605296a160a1612050a4a0736052708161a750a4a983748371838173a0739143708193a76597968787a3a943a043
private theorem box12587_1_gram10_checked : box12587_1_gram10.checkToFrom row12587Orientation.signs (fun _ => false) box12587_1_gram9_left = true :=
  Tree.checkToFrom_close_eq box12587_1_gram10_run (by decide +kernel)

private def box12587_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_1_gram9_right.bind (run row12587Orientation.signs 8 0x5362635253a963a853a8659796a3a943))).map Grid.toRows)
private def box12587_1_gram11_run0 : Option (Grid 12) := box12587_1_gram11_run0Rows.map Grid.ofRows
private theorem box12587_1_gram11_run0_eq : (box12587_1_gram9_right.bind (run row12587Orientation.signs 8 0x5362635253a963a853a8659796a3a943)) = box12587_1_gram11_run0 := by decide +kernel

private theorem box12587_1_gram11_run : box12587_1_gram9_right.bind (run row12587Orientation.signs 8 0x5362635253a963a853a8659796a3a943) = box12587_1_gram11_run0 :=
  box12587_1_gram11_run0_eq

def box12587_1_gram11 : Tree 12 := .close 8 0x5362635253a963a853a8659796a3a943
private theorem box12587_1_gram11_checked : box12587_1_gram11.checkToFrom row12587Orientation.signs (fun _ => false) box12587_1_gram9_right = true :=
  Tree.checkToFrom_close_eq box12587_1_gram11_run (by decide +kernel)

def box12587_1_gram9 : Tree 12 := .split 6 0x21305362324063a881434031 3 10 (-135389351592862) box12587_1_gram10 box12587_1_gram11
private theorem box12587_1_gram9_checked : box12587_1_gram9.checkToFrom row12587Orientation.signs (fun _ => false) box12587_1_gram8_left = true :=
  Tree.checkToFrom_split_eq box12587_1_gram9_run box12587_1_gram9_left_eq box12587_1_gram9_right_eq box12587_1_gram10_checked box12587_1_gram11_checked

private def box12587_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_1_gram8_right.bind (run row12587Orientation.signs 32 0x307663959375637595a475a453a470a460a4a394a9747483a07365a26452605287a1a9715341a04140315340a240514074304320421096ba64b970a8b49850a4b493a943984391438143a0414031))).map Grid.toRows)
private def box12587_1_gram12_run0 : Option (Grid 12) := box12587_1_gram12_run0Rows.map Grid.ofRows
private theorem box12587_1_gram12_run0_eq : (box12587_1_gram8_right.bind (run row12587Orientation.signs 32 0x307663959375637595a475a453a470a460a4a394a9747483a07365a26452605287a1a9715341a04140315340a240514074304320421096ba64b970a8b49850a4b493a943984391438143a0414031)) = box12587_1_gram12_run0 := by decide +kernel

private def box12587_1_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_1_gram12_run0.bind (run row12587Orientation.signs 7 0x307663959375637595a475a453a4))).map Grid.toRows)
private def box12587_1_gram12_run32 : Option (Grid 12) := box12587_1_gram12_run32Rows.map Grid.ofRows
private theorem box12587_1_gram12_run32_eq : (box12587_1_gram12_run0.bind (run row12587Orientation.signs 7 0x307663959375637595a475a453a4)) = box12587_1_gram12_run32 := by decide +kernel

private theorem box12587_1_gram12_run : box12587_1_gram8_right.bind (run row12587Orientation.signs 39 0x307663959375637595a475a453a470a460a4a394a9747483a07365a26452605287a1a9715341a04140315340a240514074304320421096ba64b970a8b49850a4b493a943984391438143a0414031) = box12587_1_gram12_run32 :=
  run_from_eq row12587Orientation.signs 32 7 0x307663959375637595a475a453a470a460a4a394a9747483a07365a26452605287a1a9715341a04140315340a240514074304320421096ba64b970a8b49850a4b493a943984391438143a0414031 box12587_1_gram12_run0_eq (box12587_1_gram12_run32_eq)

def box12587_1_gram12 : Tree 12 := .close 39 0x307663959375637595a475a453a470a460a4a394a9747483a07365a26452605287a1a9715341a04140315340a240514074304320421096ba64b970a8b49850a4b493a943984391438143a0414031
private theorem box12587_1_gram12_checked : box12587_1_gram12.checkToFrom row12587Orientation.signs (fun _ => false) box12587_1_gram8_right = true :=
  Tree.checkToFrom_close_eq box12587_1_gram12_run (by decide +kernel)

def box12587_1_gram8 : Tree 12 := .split 4 0xa073708163a787a3 3 4 (44918098554886) box12587_1_gram9 box12587_1_gram12
private theorem box12587_1_gram8_checked : box12587_1_gram8.checkToFrom row12587Orientation.signs (fun _ => false) box12587_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box12587_1_gram8_run box12587_1_gram8_left_eq box12587_1_gram8_right_eq box12587_1_gram9_checked box12587_1_gram12_checked

def box12587_1_gram2 : Tree 12 := .split 4 0x2130324081434031 3 10 (-158435152712701) box12587_1_gram3 box12587_1_gram8
private theorem box12587_1_gram2_checked : box12587_1_gram2.checkToFrom row12587Orientation.signs (fun _ => false) box12587_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box12587_1_gram2_run box12587_1_gram2_left_eq box12587_1_gram2_right_eq box12587_1_gram3_checked box12587_1_gram8_checked

private def box12587_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_1_gram1_right.bind (run row12587Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12587_1_gram13_run0 : Option (Grid 12) := box12587_1_gram13_run0Rows.map Grid.ofRows
private theorem box12587_1_gram13_run0_eq : (box12587_1_gram1_right.bind (run row12587Orientation.signs 2 0x43204031)) = box12587_1_gram13_run0 := by decide +kernel

private theorem box12587_1_gram13_run : box12587_1_gram1_right.bind (run row12587Orientation.signs 2 0x43204031) = box12587_1_gram13_run0 :=
  box12587_1_gram13_run0_eq

def box12587_1_gram13 : Tree 12 := .close 2 0x43204031
private theorem box12587_1_gram13_checked : box12587_1_gram13.checkToFrom row12587Orientation.signs (fun _ => false) box12587_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box12587_1_gram13_run (by decide +kernel)

def box12587_1_gram1 : Tree 12 := .split 2 0x96baa943 3 4 (75155462880132) box12587_1_gram2 box12587_1_gram13
private theorem box12587_1_gram1_checked : box12587_1_gram1.checkToFrom row12587Orientation.signs (fun _ => false) box12587_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box12587_1_gram1_run box12587_1_gram1_left_eq box12587_1_gram1_right_eq box12587_1_gram2_checked box12587_1_gram13_checked

private def box12587_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_1_gram0_right.bind (run row12587Orientation.signs 28 0x934191a743a5a9535362324053a8439898a76597a38642a5a26595a496a38573a9535362403163a8439863a753a76597987587a396a3a983))).map Grid.toRows)
private def box12587_1_gram14_run0 : Option (Grid 12) := box12587_1_gram14_run0Rows.map Grid.ofRows
private theorem box12587_1_gram14_run0_eq : (box12587_1_gram0_right.bind (run row12587Orientation.signs 28 0x934191a743a5a9535362324053a8439898a76597a38642a5a26595a496a38573a9535362403163a8439863a753a76597987587a396a3a983)) = box12587_1_gram14_run0 := by decide +kernel

private theorem box12587_1_gram14_run : box12587_1_gram0_right.bind (run row12587Orientation.signs 28 0x934191a743a5a9535362324053a8439898a76597a38642a5a26595a496a38573a9535362403163a8439863a753a76597987587a396a3a983) = box12587_1_gram14_run0 :=
  box12587_1_gram14_run0_eq

def box12587_1_gram14 : Tree 12 := .close 28 0x934191a743a5a9535362324053a8439898a76597a38642a5a26595a496a38573a9535362403163a8439863a753a76597987587a396a3a983
private theorem box12587_1_gram14_checked : box12587_1_gram14.checkToFrom row12587Orientation.signs (fun _ => false) box12587_1_gram0_right = true :=
  Tree.checkToFrom_close_eq box12587_1_gram14_run (by decide +kernel)

def box12587_1_gram0 : Tree 12 := .split 8 0x65a24381321042a57495a26521303210 3 10 (-112343550473023) box12587_1_gram1 box12587_1_gram14
private theorem box12587_1_gram0_checked : box12587_1_gram0.checkToFrom row12587Orientation.signs (fun _ => false) box12587_1_start = true :=
  Tree.checkToFrom_split_eq box12587_1_gram0_run box12587_1_gram0_left_eq box12587_1_gram0_right_eq box12587_1_gram1_checked box12587_1_gram14_checked

def box12587_1 : CoherenceTree 12 := .box box12587_1_gram0

theorem box12587_1_checked : box12587_1.withAngles row12587Pattern row12587Orientation.signs row12587Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12587Pattern) (s := row12587Orientation.signs) (cuts := row12587Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box12587_1_gram0)
    box12587_1_start_eq box12587_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
