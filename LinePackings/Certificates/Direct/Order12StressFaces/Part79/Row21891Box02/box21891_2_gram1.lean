module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box02.Bounds

/-! # Gram checks for row 21891 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21891_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_2_gram0_left.bind (run row21891Orientation.signs 8 0x215332102153a341213032102153a142))).map Grid.toRows)
private def box21891_2_gram1_run0 : Option (Grid 12) := box21891_2_gram1_run0Rows.map Grid.ofRows
private theorem box21891_2_gram1_run0_eq : (box21891_2_gram0_left.bind (run row21891Orientation.signs 8 0x215332102153a341213032102153a142)) = box21891_2_gram1_run0 := by decide +kernel

private theorem box21891_2_gram1_run : box21891_2_gram0_left.bind (run row21891Orientation.signs 8 0x215332102153a341213032102153a142) = box21891_2_gram1_run0 :=
  box21891_2_gram1_run0_eq

private def box21891_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_2_gram1_run0 0 0 2 4 (-143939403608044) false).map Grid.toRows)
private def box21891_2_gram1_left : Option (Grid 12) := box21891_2_gram1_leftRows.map Grid.ofRows
private theorem box21891_2_gram1_left_eq : splitChild? row21891Orientation.signs box21891_2_gram1_run0 0 0 2 4 (-143939403608044) false = box21891_2_gram1_left := by decide +kernel

private def box21891_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_2_gram1_run0 0 0 2 4 (-143939403608044) true).map Grid.toRows)
private def box21891_2_gram1_right : Option (Grid 12) := box21891_2_gram1_rightRows.map Grid.ofRows
private theorem box21891_2_gram1_right_eq : splitChild? row21891Orientation.signs box21891_2_gram1_run0 0 0 2 4 (-143939403608044) true = box21891_2_gram1_right := by decide +kernel

private def box21891_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_2_gram1_left.bind (run row21891Orientation.signs 5 0xa05150212174a142a042))).map Grid.toRows)
private def box21891_2_gram2_run0 : Option (Grid 12) := box21891_2_gram2_run0Rows.map Grid.ofRows
private theorem box21891_2_gram2_run0_eq : (box21891_2_gram1_left.bind (run row21891Orientation.signs 5 0xa05150212174a142a042)) = box21891_2_gram2_run0 := by decide +kernel

private theorem box21891_2_gram2_run : box21891_2_gram1_left.bind (run row21891Orientation.signs 5 0xa05150212174a142a042) = box21891_2_gram2_run0 :=
  box21891_2_gram2_run0_eq

def box21891_2_gram2 : Tree 12 := .close 5 0xa05150212174a142a042
private theorem box21891_2_gram2_checked : box21891_2_gram2.checkToFrom row21891Orientation.signs (fun _ => false) box21891_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box21891_2_gram2_run (by decide +kernel)

private def box21891_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_2_gram1_right.bind (run row21891Orientation.signs 2 0x7642a042))).map Grid.toRows)
private def box21891_2_gram3_run0 : Option (Grid 12) := box21891_2_gram3_run0Rows.map Grid.ofRows
private theorem box21891_2_gram3_run0_eq : (box21891_2_gram1_right.bind (run row21891Orientation.signs 2 0x7642a042)) = box21891_2_gram3_run0 := by decide +kernel

private theorem box21891_2_gram3_run : box21891_2_gram1_right.bind (run row21891Orientation.signs 2 0x7642a042) = box21891_2_gram3_run0 :=
  box21891_2_gram3_run0_eq

private def box21891_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_2_gram3_run0 0 0 1 2 (78145238784534) false).map Grid.toRows)
private def box21891_2_gram3_left : Option (Grid 12) := box21891_2_gram3_leftRows.map Grid.ofRows
private theorem box21891_2_gram3_left_eq : splitChild? row21891Orientation.signs box21891_2_gram3_run0 0 0 1 2 (78145238784534) false = box21891_2_gram3_left := by decide +kernel

private def box21891_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_2_gram3_run0 0 0 1 2 (78145238784534) true).map Grid.toRows)
private def box21891_2_gram3_right : Option (Grid 12) := box21891_2_gram3_rightRows.map Grid.ofRows
private theorem box21891_2_gram3_right_eq : splitChild? row21891Orientation.signs box21891_2_gram3_run0 0 0 1 2 (78145238784534) true = box21891_2_gram3_right := by decide +kernel

private def box21891_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_2_gram3_left.bind (run row21891Orientation.signs 22 0x70219460a240215332102153a05170515321502132102153a142827153213210215353213210215353213210))).map Grid.toRows)
private def box21891_2_gram4_run0 : Option (Grid 12) := box21891_2_gram4_run0Rows.map Grid.ofRows
private theorem box21891_2_gram4_run0_eq : (box21891_2_gram3_left.bind (run row21891Orientation.signs 22 0x70219460a240215332102153a05170515321502132102153a142827153213210215353213210215353213210)) = box21891_2_gram4_run0 := by decide +kernel

private theorem box21891_2_gram4_run : box21891_2_gram3_left.bind (run row21891Orientation.signs 22 0x70219460a240215332102153a05170515321502132102153a142827153213210215353213210215353213210) = box21891_2_gram4_run0 :=
  box21891_2_gram4_run0_eq

private def box21891_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_2_gram4_run0 0 0 2 4 (-124509795452454) false).map Grid.toRows)
private def box21891_2_gram4_left : Option (Grid 12) := box21891_2_gram4_leftRows.map Grid.ofRows
private theorem box21891_2_gram4_left_eq : splitChild? row21891Orientation.signs box21891_2_gram4_run0 0 0 2 4 (-124509795452454) false = box21891_2_gram4_left := by decide +kernel

private def box21891_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_2_gram4_run0 0 0 2 4 (-124509795452454) true).map Grid.toRows)
private def box21891_2_gram4_right : Option (Grid 12) := box21891_2_gram4_rightRows.map Grid.ofRows
private theorem box21891_2_gram4_right_eq : splitChild? row21891Orientation.signs box21891_2_gram4_run0 0 0 2 4 (-124509795452454) true = box21891_2_gram4_right := by decide +kernel

private def box21891_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_2_gram4_left.bind (run row21891Orientation.signs 32 0x519791879586957686939183853297819871976098baa8b9917571a4978365a263726072a83286718571827198617321702163a0a960a7609760a640954098ba86bab6a9917571a4a67461746072a8328671827173514031a3217021a7609460a940a6409540a24071a443a27562a0514031a321a960a76097609460a64061749764706465a243a28672657261726072a7627642a142a042704243515421a321a240))).map Grid.toRows)
private def box21891_2_gram5_run0 : Option (Grid 12) := box21891_2_gram5_run0Rows.map Grid.ofRows
private theorem box21891_2_gram5_run0_eq : (box21891_2_gram4_left.bind (run row21891Orientation.signs 32 0x519791879586957686939183853297819871976098baa8b9917571a4978365a263726072a83286718571827198617321702163a0a960a7609760a640954098ba86bab6a9917571a4a67461746072a8328671827173514031a3217021a7609460a940a6409540a24071a443a27562a0514031a321a960a76097609460a64061749764706465a243a28672657261726072a7627642a142a042704243515421a321a240)) = box21891_2_gram5_run0 := by decide +kernel

private def box21891_2_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_2_gram5_run0.bind (run row21891Orientation.signs 32 0x519791879586957686939183853297819871976098baa8b9917571a4978365a263726072a83286718571827198617321702163a0a960a7609760a640954098ba86bab6a9917571a4a67461746072a8328671827173514031a3217021a7609460a940))).map Grid.toRows)
private def box21891_2_gram5_run32 : Option (Grid 12) := box21891_2_gram5_run32Rows.map Grid.ofRows
private theorem box21891_2_gram5_run32_eq : (box21891_2_gram5_run0.bind (run row21891Orientation.signs 32 0x519791879586957686939183853297819871976098baa8b9917571a4978365a263726072a83286718571827198617321702163a0a960a7609760a640954098ba86bab6a9917571a4a67461746072a8328671827173514031a3217021a7609460a940)) = box21891_2_gram5_run32 := by decide +kernel

private def box21891_2_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_2_gram5_run32.bind (run row21891Orientation.signs 17 0x519791879586957686939183853297819871976098baa8b9917571a4978365a26372))).map Grid.toRows)
private def box21891_2_gram5_run64 : Option (Grid 12) := box21891_2_gram5_run64Rows.map Grid.ofRows
private theorem box21891_2_gram5_run64_eq : (box21891_2_gram5_run32.bind (run row21891Orientation.signs 17 0x519791879586957686939183853297819871976098baa8b9917571a4978365a26372)) = box21891_2_gram5_run64 := by decide +kernel

private theorem box21891_2_gram5_run : box21891_2_gram4_left.bind (run row21891Orientation.signs 81 0x519791879586957686939183853297819871976098baa8b9917571a4978365a263726072a83286718571827198617321702163a0a960a7609760a640954098ba86bab6a9917571a4a67461746072a8328671827173514031a3217021a7609460a940a6409540a24071a443a27562a0514031a321a960a76097609460a64061749764706465a243a28672657261726072a7627642a142a042704243515421a321a240) = box21891_2_gram5_run64 :=
  run_from_eq row21891Orientation.signs 32 49 0x519791879586957686939183853297819871976098baa8b9917571a4978365a263726072a83286718571827198617321702163a0a960a7609760a640954098ba86bab6a9917571a4a67461746072a8328671827173514031a3217021a7609460a940a6409540a24071a443a27562a0514031a321a960a76097609460a64061749764706465a243a28672657261726072a7627642a142a042704243515421a321a240 box21891_2_gram5_run0_eq (run_from_eq row21891Orientation.signs 32 17 0x519791879586957686939183853297819871976098baa8b9917571a4978365a263726072a83286718571827198617321702163a0a960a7609760a640954098ba86bab6a9917571a4a67461746072a8328671827173514031a3217021a7609460a940 box21891_2_gram5_run32_eq (box21891_2_gram5_run64_eq))

def box21891_2_gram5 : Tree 12 := .close 81 0x519791879586957686939183853297819871976098baa8b9917571a4978365a263726072a83286718571827198617321702163a0a960a7609760a640954098ba86bab6a9917571a4a67461746072a8328671827173514031a3217021a7609460a940a6409540a24071a443a27562a0514031a321a960a76097609460a64061749764706465a243a28672657261726072a7627642a142a042704243515421a321a240
private theorem box21891_2_gram5_checked : box21891_2_gram5.checkToFrom row21891Orientation.signs (fun _ => false) box21891_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box21891_2_gram5_run (by decide +kernel)

private def box21891_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_2_gram4_right.bind (run row21891Orientation.signs 12 0xb6a99764a9609460a64070648672437260727642a0427042))).map Grid.toRows)
private def box21891_2_gram6_run0 : Option (Grid 12) := box21891_2_gram6_run0Rows.map Grid.ofRows
private theorem box21891_2_gram6_run0_eq : (box21891_2_gram4_right.bind (run row21891Orientation.signs 12 0xb6a99764a9609460a64070648672437260727642a0427042)) = box21891_2_gram6_run0 := by decide +kernel

private theorem box21891_2_gram6_run : box21891_2_gram4_right.bind (run row21891Orientation.signs 12 0xb6a99764a9609460a64070648672437260727642a0427042) = box21891_2_gram6_run0 :=
  box21891_2_gram6_run0_eq

private def box21891_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_2_gram6_run0 0 0 1 2 (62454279551934) false).map Grid.toRows)
private def box21891_2_gram6_left : Option (Grid 12) := box21891_2_gram6_leftRows.map Grid.ofRows
private theorem box21891_2_gram6_left_eq : splitChild? row21891Orientation.signs box21891_2_gram6_run0 0 0 1 2 (62454279551934) false = box21891_2_gram6_left := by decide +kernel

private def box21891_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_2_gram6_run0 0 0 1 2 (62454279551934) true).map Grid.toRows)
private def box21891_2_gram6_right : Option (Grid 12) := box21891_2_gram6_rightRows.map Grid.ofRows
private theorem box21891_2_gram6_right_eq : splitChild? row21891Orientation.signs box21891_2_gram6_run0 0 0 1 2 (62454279551934) true = box21891_2_gram6_right := by decide +kernel

private def box21891_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_2_gram6_left.bind (run row21891Orientation.signs 32 0x85baa8b9a9b8b5a6b5868675a674a7548693a75365726372a762a342a8328532753298718271a351542173215321a9609760a64065406340213043203210b5a67164706497839853a2532153954391439043657261726072a342734271428532813270328271a35143513251405154315421a32173215321432150213210))).map Grid.toRows)
private def box21891_2_gram7_run0 : Option (Grid 12) := box21891_2_gram7_run0Rows.map Grid.ofRows
private theorem box21891_2_gram7_run0_eq : (box21891_2_gram6_left.bind (run row21891Orientation.signs 32 0x85baa8b9a9b8b5a6b5868675a674a7548693a75365726372a762a342a8328532753298718271a351542173215321a9609760a64065406340213043203210b5a67164706497839853a2532153954391439043657261726072a342734271428532813270328271a35143513251405154315421a32173215321432150213210)) = box21891_2_gram7_run0 := by decide +kernel

private def box21891_2_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_2_gram7_run0.bind (run row21891Orientation.signs 31 0x85baa8b9a9b8b5a6b5868675a674a7548693a75365726372a762a342a8328532753298718271a351542173215321a9609760a64065406340213043203210))).map Grid.toRows)
private def box21891_2_gram7_run32 : Option (Grid 12) := box21891_2_gram7_run32Rows.map Grid.ofRows
private theorem box21891_2_gram7_run32_eq : (box21891_2_gram7_run0.bind (run row21891Orientation.signs 31 0x85baa8b9a9b8b5a6b5868675a674a7548693a75365726372a762a342a8328532753298718271a351542173215321a9609760a64065406340213043203210)) = box21891_2_gram7_run32 := by decide +kernel

private theorem box21891_2_gram7_run : box21891_2_gram6_left.bind (run row21891Orientation.signs 63 0x85baa8b9a9b8b5a6b5868675a674a7548693a75365726372a762a342a8328532753298718271a351542173215321a9609760a64065406340213043203210b5a67164706497839853a2532153954391439043657261726072a342734271428532813270328271a35143513251405154315421a32173215321432150213210) = box21891_2_gram7_run32 :=
  run_from_eq row21891Orientation.signs 32 31 0x85baa8b9a9b8b5a6b5868675a674a7548693a75365726372a762a342a8328532753298718271a351542173215321a9609760a64065406340213043203210b5a67164706497839853a2532153954391439043657261726072a342734271428532813270328271a35143513251405154315421a32173215321432150213210 box21891_2_gram7_run0_eq (box21891_2_gram7_run32_eq)

def box21891_2_gram7 : Tree 12 := .close 63 0x85baa8b9a9b8b5a6b5868675a674a7548693a75365726372a762a342a8328532753298718271a351542173215321a9609760a64065406340213043203210b5a67164706497839853a2532153954391439043657261726072a342734271428532813270328271a35143513251405154315421a32173215321432150213210
private theorem box21891_2_gram7_checked : box21891_2_gram7.checkToFrom row21891Orientation.signs (fun _ => false) box21891_2_gram6_left = true :=
  Tree.checkToFrom_close_eq box21891_2_gram7_run (by decide +kernel)

private def box21891_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_2_gram6_right.bind (run row21891Orientation.signs 32 0x71868176716461939183869098baa8b9a9b8986098baa8b98693a960986098ba869360729861a821a960a64098ba86baa2538671a051a821a321a960a64070649163a253637261726072a342a14280328271a32173215321432170213210))).map Grid.toRows)
private def box21891_2_gram8_run0 : Option (Grid 12) := box21891_2_gram8_run0Rows.map Grid.ofRows
private theorem box21891_2_gram8_run0_eq : (box21891_2_gram6_right.bind (run row21891Orientation.signs 32 0x71868176716461939183869098baa8b9a9b8986098baa8b98693a960986098ba869360729861a821a960a64098ba86baa2538671a051a821a321a960a64070649163a253637261726072a342a14280328271a32173215321432170213210)) = box21891_2_gram8_run0 := by decide +kernel

private def box21891_2_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_2_gram8_run0.bind (run row21891Orientation.signs 15 0x71868176716461939183869098baa8b9a9b8986098baa8b98693a9609860))).map Grid.toRows)
private def box21891_2_gram8_run32 : Option (Grid 12) := box21891_2_gram8_run32Rows.map Grid.ofRows
private theorem box21891_2_gram8_run32_eq : (box21891_2_gram8_run0.bind (run row21891Orientation.signs 15 0x71868176716461939183869098baa8b9a9b8986098baa8b98693a9609860)) = box21891_2_gram8_run32 := by decide +kernel

private theorem box21891_2_gram8_run : box21891_2_gram6_right.bind (run row21891Orientation.signs 47 0x71868176716461939183869098baa8b9a9b8986098baa8b98693a960986098ba869360729861a821a960a64098ba86baa2538671a051a821a321a960a64070649163a253637261726072a342a14280328271a32173215321432170213210) = box21891_2_gram8_run32 :=
  run_from_eq row21891Orientation.signs 32 15 0x71868176716461939183869098baa8b9a9b8986098baa8b98693a960986098ba869360729861a821a960a64098ba86baa2538671a051a821a321a960a64070649163a253637261726072a342a14280328271a32173215321432170213210 box21891_2_gram8_run0_eq (box21891_2_gram8_run32_eq)

def box21891_2_gram8 : Tree 12 := .close 47 0x71868176716461939183869098baa8b9a9b8986098baa8b98693a960986098ba869360729861a821a960a64098ba86baa2538671a051a821a321a960a64070649163a253637261726072a342a14280328271a32173215321432170213210
private theorem box21891_2_gram8_checked : box21891_2_gram8.checkToFrom row21891Orientation.signs (fun _ => false) box21891_2_gram6_right = true :=
  Tree.checkToFrom_close_eq box21891_2_gram8_run (by decide +kernel)

def box21891_2_gram6 : Tree 12 := .split 12 0xb6a99764a9609460a64070648672437260727642a0427042 1 2 (62454279551934) box21891_2_gram7 box21891_2_gram8
private theorem box21891_2_gram6_checked : box21891_2_gram6.checkToFrom row21891Orientation.signs (fun _ => false) box21891_2_gram4_right = true :=
  Tree.checkToFrom_split_eq box21891_2_gram6_run box21891_2_gram6_left_eq box21891_2_gram6_right_eq box21891_2_gram7_checked box21891_2_gram8_checked

def box21891_2_gram4 : Tree 12 := .split 22 0x70219460a240215332102153a05170515321502132102153a142827153213210215353213210215353213210 2 4 (-124509795452454) box21891_2_gram5 box21891_2_gram6
private theorem box21891_2_gram4_checked : box21891_2_gram4.checkToFrom row21891Orientation.signs (fun _ => false) box21891_2_gram3_left = true :=
  Tree.checkToFrom_split_eq box21891_2_gram4_run box21891_2_gram4_left_eq box21891_2_gram4_right_eq box21891_2_gram5_checked box21891_2_gram6_checked

private def box21891_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_2_gram3_right.bind (run row21891Orientation.signs 32 0x98bab6a9b2a6b283b3a29460a940b6a9b2a6b283b3a260728271a8217021a9609460a940b6a9b2a671a4a67470646072a73281328271823140317321432170219460a9403210b6a971a47064a25343726072a73281328271a051a34182314031a3217321532143215021a9609460213032107064a25343726072a051a34143217021213032102130321021303210a1427051502121303210))).map Grid.toRows)
private def box21891_2_gram9_run0 : Option (Grid 12) := box21891_2_gram9_run0Rows.map Grid.ofRows
private theorem box21891_2_gram9_run0_eq : (box21891_2_gram3_right.bind (run row21891Orientation.signs 32 0x98bab6a9b2a6b283b3a29460a940b6a9b2a6b283b3a260728271a8217021a9609460a940b6a9b2a671a4a67470646072a73281328271823140317321432170219460a9403210b6a971a47064a25343726072a73281328271a051a34182314031a3217321532143215021a9609460213032107064a25343726072a051a34143217021213032102130321021303210a1427051502121303210)) = box21891_2_gram9_run0 := by decide +kernel

private def box21891_2_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_2_gram9_run0.bind (run row21891Orientation.signs 32 0x98bab6a9b2a6b283b3a29460a940b6a9b2a6b283b3a260728271a8217021a9609460a940b6a9b2a671a4a67470646072a73281328271823140317321432170219460a9403210b6a971a47064a25343726072a73281328271))).map Grid.toRows)
private def box21891_2_gram9_run32 : Option (Grid 12) := box21891_2_gram9_run32Rows.map Grid.ofRows
private theorem box21891_2_gram9_run32_eq : (box21891_2_gram9_run0.bind (run row21891Orientation.signs 32 0x98bab6a9b2a6b283b3a29460a940b6a9b2a6b283b3a260728271a8217021a9609460a940b6a9b2a671a4a67470646072a73281328271823140317321432170219460a9403210b6a971a47064a25343726072a73281328271)) = box21891_2_gram9_run32 := by decide +kernel

private def box21891_2_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_2_gram9_run32.bind (run row21891Orientation.signs 12 0x98bab6a9b2a6b283b3a29460a940b6a9b2a6b283b3a26072))).map Grid.toRows)
private def box21891_2_gram9_run64 : Option (Grid 12) := box21891_2_gram9_run64Rows.map Grid.ofRows
private theorem box21891_2_gram9_run64_eq : (box21891_2_gram9_run32.bind (run row21891Orientation.signs 12 0x98bab6a9b2a6b283b3a29460a940b6a9b2a6b283b3a26072)) = box21891_2_gram9_run64 := by decide +kernel

private theorem box21891_2_gram9_run : box21891_2_gram3_right.bind (run row21891Orientation.signs 76 0x98bab6a9b2a6b283b3a29460a940b6a9b2a6b283b3a260728271a8217021a9609460a940b6a9b2a671a4a67470646072a73281328271823140317321432170219460a9403210b6a971a47064a25343726072a73281328271a051a34182314031a3217321532143215021a9609460213032107064a25343726072a051a34143217021213032102130321021303210a1427051502121303210) = box21891_2_gram9_run64 :=
  run_from_eq row21891Orientation.signs 32 44 0x98bab6a9b2a6b283b3a29460a940b6a9b2a6b283b3a260728271a8217021a9609460a940b6a9b2a671a4a67470646072a73281328271823140317321432170219460a9403210b6a971a47064a25343726072a73281328271a051a34182314031a3217321532143215021a9609460213032107064a25343726072a051a34143217021213032102130321021303210a1427051502121303210 box21891_2_gram9_run0_eq (run_from_eq row21891Orientation.signs 32 12 0x98bab6a9b2a6b283b3a29460a940b6a9b2a6b283b3a260728271a8217021a9609460a940b6a9b2a671a4a67470646072a73281328271823140317321432170219460a9403210b6a971a47064a25343726072a73281328271 box21891_2_gram9_run32_eq (box21891_2_gram9_run64_eq))

private def box21891_2_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_2_gram9_run64 0 0 2 4 (-124509795452454) false).map Grid.toRows)
private def box21891_2_gram9_left : Option (Grid 12) := box21891_2_gram9_leftRows.map Grid.ofRows
private theorem box21891_2_gram9_left_eq : splitChild? row21891Orientation.signs box21891_2_gram9_run64 0 0 2 4 (-124509795452454) false = box21891_2_gram9_left := by decide +kernel

private def box21891_2_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_2_gram9_run64 0 0 2 4 (-124509795452454) true).map Grid.toRows)
private def box21891_2_gram9_right : Option (Grid 12) := box21891_2_gram9_rightRows.map Grid.ofRows
private theorem box21891_2_gram9_right_eq : splitChild? row21891Orientation.signs box21891_2_gram9_run64 0 0 2 4 (-124509795452454) true = box21891_2_gram9_right := by decide +kernel

private def box21891_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_2_gram9_left.bind (run row21891Orientation.signs 32 0x9762764276919781987197619241423197219421619094609160321098ba92baa8b9a9b6b2a671a421a4a674716498a3b283a2539143b3a243a260a240a2a76297627642a342a1426142a042a732a341a2414031a8214321a940a240))).map Grid.toRows)
private def box21891_2_gram10_run0 : Option (Grid 12) := box21891_2_gram10_run0Rows.map Grid.ofRows
private theorem box21891_2_gram10_run0_eq : (box21891_2_gram9_left.bind (run row21891Orientation.signs 32 0x9762764276919781987197619241423197219421619094609160321098ba92baa8b9a9b6b2a671a421a4a674716498a3b283a2539143b3a243a260a240a2a76297627642a342a1426142a042a732a341a2414031a8214321a940a240)) = box21891_2_gram10_run0 := by decide +kernel

private def box21891_2_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_2_gram10_run0.bind (run row21891Orientation.signs 14 0x97627642769197819871976192414231972194216190946091603210))).map Grid.toRows)
private def box21891_2_gram10_run32 : Option (Grid 12) := box21891_2_gram10_run32Rows.map Grid.ofRows
private theorem box21891_2_gram10_run32_eq : (box21891_2_gram10_run0.bind (run row21891Orientation.signs 14 0x97627642769197819871976192414231972194216190946091603210)) = box21891_2_gram10_run32 := by decide +kernel

private theorem box21891_2_gram10_run : box21891_2_gram9_left.bind (run row21891Orientation.signs 46 0x9762764276919781987197619241423197219421619094609160321098ba92baa8b9a9b6b2a671a421a4a674716498a3b283a2539143b3a243a260a240a2a76297627642a342a1426142a042a732a341a2414031a8214321a940a240) = box21891_2_gram10_run32 :=
  run_from_eq row21891Orientation.signs 32 14 0x9762764276919781987197619241423197219421619094609160321098ba92baa8b9a9b6b2a671a421a4a674716498a3b283a2539143b3a243a260a240a2a76297627642a342a1426142a042a732a341a2414031a8214321a940a240 box21891_2_gram10_run0_eq (box21891_2_gram10_run32_eq)

def box21891_2_gram10 : Tree 12 := .close 46 0x9762764276919781987197619241423197219421619094609160321098ba92baa8b9a9b6b2a671a421a4a674716498a3b283a2539143b3a243a260a240a2a76297627642a342a1426142a042a732a341a2414031a8214321a940a240
private theorem box21891_2_gram10_checked : box21891_2_gram10.checkToFrom row21891Orientation.signs (fun _ => false) box21891_2_gram9_left = true :=
  Tree.checkToFrom_close_eq box21891_2_gram10_run (by decide +kernel)

private def box21891_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_2_gram9_right.bind (run row21891Orientation.signs 18 0x90baa0b9b0a6b086b083b3a280328671a96086bab2a671a4a674867261726072a7627642))).map Grid.toRows)
private def box21891_2_gram11_run0 : Option (Grid 12) := box21891_2_gram11_run0Rows.map Grid.ofRows
private theorem box21891_2_gram11_run0_eq : (box21891_2_gram9_right.bind (run row21891Orientation.signs 18 0x90baa0b9b0a6b086b083b3a280328671a96086bab2a671a4a674867261726072a7627642)) = box21891_2_gram11_run0 := by decide +kernel

private theorem box21891_2_gram11_run : box21891_2_gram9_right.bind (run row21891Orientation.signs 18 0x90baa0b9b0a6b086b083b3a280328671a96086bab2a671a4a674867261726072a7627642) = box21891_2_gram11_run0 :=
  box21891_2_gram11_run0_eq

def box21891_2_gram11 : Tree 12 := .close 18 0x90baa0b9b0a6b086b083b3a280328671a96086bab2a671a4a674867261726072a7627642
private theorem box21891_2_gram11_checked : box21891_2_gram11.checkToFrom row21891Orientation.signs (fun _ => false) box21891_2_gram9_right = true :=
  Tree.checkToFrom_close_eq box21891_2_gram11_run (by decide +kernel)

def box21891_2_gram9 : Tree 12 := .split 76 0x98bab6a9b2a6b283b3a29460a940b6a9b2a6b283b3a260728271a8217021a9609460a940b6a9b2a671a4a67470646072a73281328271823140317321432170219460a9403210b6a971a47064a25343726072a73281328271a051a34182314031a3217321532143215021a9609460213032107064a25343726072a051a34143217021213032102130321021303210a1427051502121303210 2 4 (-124509795452454) box21891_2_gram10 box21891_2_gram11
private theorem box21891_2_gram9_checked : box21891_2_gram9.checkToFrom row21891Orientation.signs (fun _ => false) box21891_2_gram3_right = true :=
  Tree.checkToFrom_split_eq box21891_2_gram9_run box21891_2_gram9_left_eq box21891_2_gram9_right_eq box21891_2_gram10_checked box21891_2_gram11_checked

def box21891_2_gram3 : Tree 12 := .split 2 0x7642a042 1 2 (78145238784534) box21891_2_gram4 box21891_2_gram9
private theorem box21891_2_gram3_checked : box21891_2_gram3.checkToFrom row21891Orientation.signs (fun _ => false) box21891_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box21891_2_gram3_run box21891_2_gram3_left_eq box21891_2_gram3_right_eq box21891_2_gram4_checked box21891_2_gram9_checked

def box21891_2_gram1 : Tree 12 := .split 8 0x215332102153a341213032102153a142 2 4 (-143939403608044) box21891_2_gram2 box21891_2_gram3
theorem box21891_2_gram1_checked : box21891_2_gram1.checkToFrom row21891Orientation.signs (fun _ => false) box21891_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box21891_2_gram1_run box21891_2_gram1_left_eq box21891_2_gram1_right_eq box21891_2_gram2_checked box21891_2_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
