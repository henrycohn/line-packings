module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21924Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part80.Row21924Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21924 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21924_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21924Pattern row21924Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box21924_10_start : Option (Grid 12) := box21924_10_startRows.map Grid.ofRows
private theorem box21924_10_start_eq : (some (angleStart row21924Pattern row21924Cuts (209329421742506, 209698857649439))) = box21924_10_start := by decide +kernel

private def box21924_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21924_10_start.bind (run row21924Orientation.signs 30 0x2153213032102153a532213032102153b4a1a37153713210b17571a4a18421535031502121303210a18742a686a42153537173513251853121303210))).map Grid.toRows)
private def box21924_10_gram0_run0 : Option (Grid 12) := box21924_10_gram0_run0Rows.map Grid.ofRows
private theorem box21924_10_gram0_run0_eq : (box21924_10_start.bind (run row21924Orientation.signs 30 0x2153213032102153a532213032102153b4a1a37153713210b17571a4a18421535031502121303210a18742a686a42153537173513251853121303210)) = box21924_10_gram0_run0 := by decide +kernel

private theorem box21924_10_gram0_run : box21924_10_start.bind (run row21924Orientation.signs 30 0x2153213032102153a532213032102153b4a1a37153713210b17571a4a18421535031502121303210a18742a686a42153537173513251853121303210) = box21924_10_gram0_run0 :=
  box21924_10_gram0_run0_eq

private def box21924_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21924Orientation.signs box21924_10_gram0_run0 0 0 3 4 (117654378005927) false).map Grid.toRows)
private def box21924_10_gram0_left : Option (Grid 12) := box21924_10_gram0_leftRows.map Grid.ofRows
private theorem box21924_10_gram0_left_eq : splitChild? row21924Orientation.signs box21924_10_gram0_run0 0 0 3 4 (117654378005927) false = box21924_10_gram0_left := by decide +kernel

private def box21924_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21924Orientation.signs box21924_10_gram0_run0 0 0 3 4 (117654378005927) true).map Grid.toRows)
private def box21924_10_gram0_right : Option (Grid 12) := box21924_10_gram0_rightRows.map Grid.ofRows
private theorem box21924_10_gram0_right_eq : splitChild? row21924Orientation.signs box21924_10_gram0_run0 0 0 3 4 (117654378005927) true = box21924_10_gram0_right := by decide +kernel

private def box21924_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21924_10_gram0_left.bind (run row21924Orientation.signs 14 0x768486407642b051a051805140318574425343515487a54185415431))).map Grid.toRows)
private def box21924_10_gram1_run0 : Option (Grid 12) := box21924_10_gram1_run0Rows.map Grid.ofRows
private theorem box21924_10_gram1_run0_eq : (box21924_10_gram0_left.bind (run row21924Orientation.signs 14 0x768486407642b051a051805140318574425343515487a54185415431)) = box21924_10_gram1_run0 := by decide +kernel

private theorem box21924_10_gram1_run : box21924_10_gram0_left.bind (run row21924Orientation.signs 14 0x768486407642b051a051805140318574425343515487a54185415431) = box21924_10_gram1_run0 :=
  box21924_10_gram1_run0_eq

private def box21924_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21924Orientation.signs box21924_10_gram1_run0 0 0 3 4 (96631277045953) false).map Grid.toRows)
private def box21924_10_gram1_left : Option (Grid 12) := box21924_10_gram1_leftRows.map Grid.ofRows
private theorem box21924_10_gram1_left_eq : splitChild? row21924Orientation.signs box21924_10_gram1_run0 0 0 3 4 (96631277045953) false = box21924_10_gram1_left := by decide +kernel

private def box21924_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21924Orientation.signs box21924_10_gram1_run0 0 0 3 4 (96631277045953) true).map Grid.toRows)
private def box21924_10_gram1_right : Option (Grid 12) := box21924_10_gram1_rightRows.map Grid.ofRows
private theorem box21924_10_gram1_right_eq : splitChild? row21924Orientation.signs box21924_10_gram1_run0 0 0 3 4 (96631277045953) true = box21924_10_gram1_right := by decide +kernel

private def box21924_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21924_10_gram1_left.bind (run row21924Orientation.signs 1 0x8543))).map Grid.toRows)
private def box21924_10_gram2_run0 : Option (Grid 12) := box21924_10_gram2_run0Rows.map Grid.ofRows
private theorem box21924_10_gram2_run0_eq : (box21924_10_gram1_left.bind (run row21924Orientation.signs 1 0x8543)) = box21924_10_gram2_run0 := by decide +kernel

private theorem box21924_10_gram2_run : box21924_10_gram1_left.bind (run row21924Orientation.signs 1 0x8543) = box21924_10_gram2_run0 :=
  box21924_10_gram2_run0_eq

def box21924_10_gram2 : Tree 12 := .close 1 0x8543
private theorem box21924_10_gram2_checked : box21924_10_gram2.checkToFrom row21924Orientation.signs (fun _ => false) box21924_10_gram1_left = true :=
  Tree.checkToFrom_close_eq box21924_10_gram2_run (by decide +kernel)

private def box21924_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21924_10_gram1_right.bind (run row21924Orientation.signs 32 0x43b9b3a9b4a8a387a9b594b5b4a57385b375a58475845384a5748574b854548395438543b4a0a960946054875384a0848574b0549043607254815371805185417031b4a0946071a470a4a184a084b0548143904340319460))).map Grid.toRows)
private def box21924_10_gram3_run0 : Option (Grid 12) := box21924_10_gram3_run0Rows.map Grid.ofRows
private theorem box21924_10_gram3_run0_eq : (box21924_10_gram1_right.bind (run row21924Orientation.signs 32 0x43b9b3a9b4a8a387a9b594b5b4a57385b375a58475845384a5748574b854548395438543b4a0a960946054875384a0848574b0549043607254815371805185417031b4a0946071a470a4a184a084b0548143904340319460)) = box21924_10_gram3_run0 := by decide +kernel

private def box21924_10_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21924_10_gram3_run0.bind (run row21924Orientation.signs 12 0x43b9b3a9b4a8a387a9b594b5b4a57385b375a58475845384))).map Grid.toRows)
private def box21924_10_gram3_run32 : Option (Grid 12) := box21924_10_gram3_run32Rows.map Grid.ofRows
private theorem box21924_10_gram3_run32_eq : (box21924_10_gram3_run0.bind (run row21924Orientation.signs 12 0x43b9b3a9b4a8a387a9b594b5b4a57385b375a58475845384)) = box21924_10_gram3_run32 := by decide +kernel

private theorem box21924_10_gram3_run : box21924_10_gram1_right.bind (run row21924Orientation.signs 44 0x43b9b3a9b4a8a387a9b594b5b4a57385b375a58475845384a5748574b854548395438543b4a0a960946054875384a0848574b0549043607254815371805185417031b4a0946071a470a4a184a084b0548143904340319460) = box21924_10_gram3_run32 :=
  run_from_eq row21924Orientation.signs 32 12 0x43b9b3a9b4a8a387a9b594b5b4a57385b375a58475845384a5748574b854548395438543b4a0a960946054875384a0848574b0549043607254815371805185417031b4a0946071a470a4a184a084b0548143904340319460 box21924_10_gram3_run0_eq (box21924_10_gram3_run32_eq)

def box21924_10_gram3 : Tree 12 := .close 44 0x43b9b3a9b4a8a387a9b594b5b4a57385b375a58475845384a5748574b854548395438543b4a0a960946054875384a0848574b0549043607254815371805185417031b4a0946071a470a4a184a084b0548143904340319460
private theorem box21924_10_gram3_checked : box21924_10_gram3.checkToFrom row21924Orientation.signs (fun _ => false) box21924_10_gram1_right = true :=
  Tree.checkToFrom_close_eq box21924_10_gram3_run (by decide +kernel)

def box21924_10_gram1 : Tree 12 := .split 14 0x768486407642b051a051805140318574425343515487a54185415431 3 4 (96631277045953) box21924_10_gram2 box21924_10_gram3
private theorem box21924_10_gram1_checked : box21924_10_gram1.checkToFrom row21924Orientation.signs (fun _ => false) box21924_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box21924_10_gram1_run box21924_10_gram1_left_eq box21924_10_gram1_right_eq box21924_10_gram2_checked box21924_10_gram3_checked

private def box21924_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21924_10_gram0_right.bind (run row21924Orientation.signs 18 0x213032102153213032102153213032102153213032102153213032102153a05121303210))).map Grid.toRows)
private def box21924_10_gram4_run0 : Option (Grid 12) := box21924_10_gram4_run0Rows.map Grid.ofRows
private theorem box21924_10_gram4_run0_eq : (box21924_10_gram0_right.bind (run row21924Orientation.signs 18 0x213032102153213032102153213032102153213032102153213032102153a05121303210)) = box21924_10_gram4_run0 := by decide +kernel

private theorem box21924_10_gram4_run : box21924_10_gram0_right.bind (run row21924Orientation.signs 18 0x213032102153213032102153213032102153213032102153213032102153a05121303210) = box21924_10_gram4_run0 :=
  box21924_10_gram4_run0_eq

private def box21924_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21924Orientation.signs box21924_10_gram4_run0 0 0 3 4 (139489378011393) false).map Grid.toRows)
private def box21924_10_gram4_left : Option (Grid 12) := box21924_10_gram4_leftRows.map Grid.ofRows
private theorem box21924_10_gram4_left_eq : splitChild? row21924Orientation.signs box21924_10_gram4_run0 0 0 3 4 (139489378011393) false = box21924_10_gram4_left := by decide +kernel

private def box21924_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21924Orientation.signs box21924_10_gram4_run0 0 0 3 4 (139489378011393) true).map Grid.toRows)
private def box21924_10_gram4_right : Option (Grid 12) := box21924_10_gram4_rightRows.map Grid.ofRows
private theorem box21924_10_gram4_right_eq : splitChild? row21924Orientation.signs box21924_10_gram4_run0 0 0 3 4 (139489378011393) true = box21924_10_gram4_right := by decide +kernel

private def box21924_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21924_10_gram4_left.bind (run row21924Orientation.signs 14 0x976460a294607684a27360a28640764070a47384a0848043a3414031))).map Grid.toRows)
private def box21924_10_gram5_run0 : Option (Grid 12) := box21924_10_gram5_run0Rows.map Grid.ofRows
private theorem box21924_10_gram5_run0_eq : (box21924_10_gram4_left.bind (run row21924Orientation.signs 14 0x976460a294607684a27360a28640764070a47384a0848043a3414031)) = box21924_10_gram5_run0 := by decide +kernel

private theorem box21924_10_gram5_run : box21924_10_gram4_left.bind (run row21924Orientation.signs 14 0x976460a294607684a27360a28640764070a47384a0848043a3414031) = box21924_10_gram5_run0 :=
  box21924_10_gram5_run0_eq

private def box21924_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21924Orientation.signs box21924_10_gram5_run0 0 0 3 4 (128571878008660) false).map Grid.toRows)
private def box21924_10_gram5_left : Option (Grid 12) := box21924_10_gram5_leftRows.map Grid.ofRows
private theorem box21924_10_gram5_left_eq : splitChild? row21924Orientation.signs box21924_10_gram5_run0 0 0 3 4 (128571878008660) false = box21924_10_gram5_left := by decide +kernel

private def box21924_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21924Orientation.signs box21924_10_gram5_run0 0 0 3 4 (128571878008660) true).map Grid.toRows)
private def box21924_10_gram5_right : Option (Grid 12) := box21924_10_gram5_rightRows.map Grid.ofRows
private theorem box21924_10_gram5_right_eq : splitChild? row21924Orientation.signs box21924_10_gram5_run0 0 0 3 4 (128571878008660) true = box21924_10_gram5_right := by decide +kernel

private def box21924_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21924_10_gram5_left.bind (run row21924Orientation.signs 32 0x436063a9a9b5954360a254a194a09460a940634095baa5b9a3b9a9b5a2739543a04360a254a19460a94095baa5b9a3b9a9b5a2739543a04360a29460a94095baa5b9a3b995b7a9b5b3759784a273954360a275329460a94098403210a5b995b7a9b59784a2732153954360a2a532753254319460a94098402130321095b797b5a27321539743954360a275325371946071a47384a184a084a273814390438043a541a34154314031))).map Grid.toRows)
private def box21924_10_gram6_run0 : Option (Grid 12) := box21924_10_gram6_run0Rows.map Grid.ofRows
private theorem box21924_10_gram6_run0_eq : (box21924_10_gram5_left.bind (run row21924Orientation.signs 32 0x436063a9a9b5954360a254a194a09460a940634095baa5b9a3b9a9b5a2739543a04360a254a19460a94095baa5b9a3b9a9b5a2739543a04360a29460a94095baa5b9a3b995b7a9b5b3759784a273954360a275329460a94098403210a5b995b7a9b59784a2732153954360a2a532753254319460a94098402130321095b797b5a27321539743954360a275325371946071a47384a184a084a273814390438043a541a34154314031)) = box21924_10_gram6_run0 := by decide +kernel

private def box21924_10_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21924_10_gram6_run0.bind (run row21924Orientation.signs 32 0x436063a9a9b5954360a254a194a09460a940634095baa5b9a3b9a9b5a2739543a04360a254a19460a94095baa5b9a3b9a9b5a2739543a04360a29460a94095baa5b9a3b995b7a9b5b3759784a273954360a275329460a94098403210a5b995b7a9b59784a2732153))).map Grid.toRows)
private def box21924_10_gram6_run32 : Option (Grid 12) := box21924_10_gram6_run32Rows.map Grid.ofRows
private theorem box21924_10_gram6_run32_eq : (box21924_10_gram6_run0.bind (run row21924Orientation.signs 32 0x436063a9a9b5954360a254a194a09460a940634095baa5b9a3b9a9b5a2739543a04360a254a19460a94095baa5b9a3b9a9b5a2739543a04360a29460a94095baa5b9a3b995b7a9b5b3759784a273954360a275329460a94098403210a5b995b7a9b59784a2732153)) = box21924_10_gram6_run32 := by decide +kernel

private def box21924_10_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21924_10_gram6_run32.bind (run row21924Orientation.signs 20 0x436063a9a9b5954360a254a194a09460a940634095baa5b9a3b9a9b5a2739543a04360a254a19460))).map Grid.toRows)
private def box21924_10_gram6_run64 : Option (Grid 12) := box21924_10_gram6_run64Rows.map Grid.ofRows
private theorem box21924_10_gram6_run64_eq : (box21924_10_gram6_run32.bind (run row21924Orientation.signs 20 0x436063a9a9b5954360a254a194a09460a940634095baa5b9a3b9a9b5a2739543a04360a254a19460)) = box21924_10_gram6_run64 := by decide +kernel

private theorem box21924_10_gram6_run : box21924_10_gram5_left.bind (run row21924Orientation.signs 84 0x436063a9a9b5954360a254a194a09460a940634095baa5b9a3b9a9b5a2739543a04360a254a19460a94095baa5b9a3b9a9b5a2739543a04360a29460a94095baa5b9a3b995b7a9b5b3759784a273954360a275329460a94098403210a5b995b7a9b59784a2732153954360a2a532753254319460a94098402130321095b797b5a27321539743954360a275325371946071a47384a184a084a273814390438043a541a34154314031) = box21924_10_gram6_run64 :=
  run_from_eq row21924Orientation.signs 32 52 0x436063a9a9b5954360a254a194a09460a940634095baa5b9a3b9a9b5a2739543a04360a254a19460a94095baa5b9a3b9a9b5a2739543a04360a29460a94095baa5b9a3b995b7a9b5b3759784a273954360a275329460a94098403210a5b995b7a9b59784a2732153954360a2a532753254319460a94098402130321095b797b5a27321539743954360a275325371946071a47384a184a084a273814390438043a541a34154314031 box21924_10_gram6_run0_eq (run_from_eq row21924Orientation.signs 32 20 0x436063a9a9b5954360a254a194a09460a940634095baa5b9a3b9a9b5a2739543a04360a254a19460a94095baa5b9a3b9a9b5a2739543a04360a29460a94095baa5b9a3b995b7a9b5b3759784a273954360a275329460a94098403210a5b995b7a9b59784a2732153 box21924_10_gram6_run32_eq (box21924_10_gram6_run64_eq))

def box21924_10_gram6 : Tree 12 := .close 84 0x436063a9a9b5954360a254a194a09460a940634095baa5b9a3b9a9b5a2739543a04360a254a19460a94095baa5b9a3b9a9b5a2739543a04360a29460a94095baa5b9a3b995b7a9b5b3759784a273954360a275329460a94098403210a5b995b7a9b59784a2732153954360a2a532753254319460a94098402130321095b797b5a27321539743954360a275325371946071a47384a184a084a273814390438043a541a34154314031
private theorem box21924_10_gram6_checked : box21924_10_gram6.checkToFrom row21924Orientation.signs (fun _ => false) box21924_10_gram5_left = true :=
  Tree.checkToFrom_close_eq box21924_10_gram6_run (by decide +kernel)

private def box21924_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21924_10_gram5_right.bind (run row21924Orientation.signs 1 0x8043))).map Grid.toRows)
private def box21924_10_gram7_run0 : Option (Grid 12) := box21924_10_gram7_run0Rows.map Grid.ofRows
private theorem box21924_10_gram7_run0_eq : (box21924_10_gram5_right.bind (run row21924Orientation.signs 1 0x8043)) = box21924_10_gram7_run0 := by decide +kernel

private theorem box21924_10_gram7_run : box21924_10_gram5_right.bind (run row21924Orientation.signs 1 0x8043) = box21924_10_gram7_run0 :=
  box21924_10_gram7_run0_eq

def box21924_10_gram7 : Tree 12 := .close 1 0x8043
private theorem box21924_10_gram7_checked : box21924_10_gram7.checkToFrom row21924Orientation.signs (fun _ => false) box21924_10_gram5_right = true :=
  Tree.checkToFrom_close_eq box21924_10_gram7_run (by decide +kernel)

def box21924_10_gram5 : Tree 12 := .split 14 0x976460a294607684a27360a28640764070a47384a0848043a3414031 3 4 (128571878008660) box21924_10_gram6 box21924_10_gram7
private theorem box21924_10_gram5_checked : box21924_10_gram5.checkToFrom row21924Orientation.signs (fun _ => false) box21924_10_gram4_left = true :=
  Tree.checkToFrom_split_eq box21924_10_gram5_run box21924_10_gram5_left_eq box21924_10_gram5_right_eq box21924_10_gram6_checked box21924_10_gram7_checked

private def box21924_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21924_10_gram4_right.bind (run row21924Orientation.signs 1 0x8043))).map Grid.toRows)
private def box21924_10_gram8_run0 : Option (Grid 12) := box21924_10_gram8_run0Rows.map Grid.ofRows
private theorem box21924_10_gram8_run0_eq : (box21924_10_gram4_right.bind (run row21924Orientation.signs 1 0x8043)) = box21924_10_gram8_run0 := by decide +kernel

private theorem box21924_10_gram8_run : box21924_10_gram4_right.bind (run row21924Orientation.signs 1 0x8043) = box21924_10_gram8_run0 :=
  box21924_10_gram8_run0_eq

def box21924_10_gram8 : Tree 12 := .close 1 0x8043
private theorem box21924_10_gram8_checked : box21924_10_gram8.checkToFrom row21924Orientation.signs (fun _ => false) box21924_10_gram4_right = true :=
  Tree.checkToFrom_close_eq box21924_10_gram8_run (by decide +kernel)

def box21924_10_gram4 : Tree 12 := .split 18 0x213032102153213032102153213032102153213032102153213032102153a05121303210 3 4 (139489378011393) box21924_10_gram5 box21924_10_gram8
private theorem box21924_10_gram4_checked : box21924_10_gram4.checkToFrom row21924Orientation.signs (fun _ => false) box21924_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box21924_10_gram4_run box21924_10_gram4_left_eq box21924_10_gram4_right_eq box21924_10_gram5_checked box21924_10_gram8_checked

def box21924_10_gram0 : Tree 12 := .split 30 0x2153213032102153a532213032102153b4a1a37153713210b17571a4a18421535031502121303210a18742a686a42153537173513251853121303210 3 4 (117654378005927) box21924_10_gram1 box21924_10_gram4
private theorem box21924_10_gram0_checked : box21924_10_gram0.checkToFrom row21924Orientation.signs (fun _ => false) box21924_10_start = true :=
  Tree.checkToFrom_split_eq box21924_10_gram0_run box21924_10_gram0_left_eq box21924_10_gram0_right_eq box21924_10_gram1_checked box21924_10_gram4_checked

def box21924_10 : CoherenceTree 12 := .box box21924_10_gram0

theorem box21924_10_checked : box21924_10.withAngles row21924Pattern row21924Orientation.signs row21924Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21924Pattern) (s := row21924Orientation.signs) (cuts := row21924Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box21924_10_gram0)
    box21924_10_start_eq box21924_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
