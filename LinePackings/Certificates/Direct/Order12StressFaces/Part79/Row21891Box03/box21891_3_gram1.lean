module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box03.Bounds

/-! # Gram checks for row 21891 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21891_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_3_gram0_left.bind (run row21891Orientation.signs 6 0x2153a34132102153a1422130))).map Grid.toRows)
private def box21891_3_gram1_run0 : Option (Grid 12) := box21891_3_gram1_run0Rows.map Grid.ofRows
private theorem box21891_3_gram1_run0_eq : (box21891_3_gram0_left.bind (run row21891Orientation.signs 6 0x2153a34132102153a1422130)) = box21891_3_gram1_run0 := by decide +kernel

private theorem box21891_3_gram1_run : box21891_3_gram0_left.bind (run row21891Orientation.signs 6 0x2153a34132102153a1422130) = box21891_3_gram1_run0 :=
  box21891_3_gram1_run0_eq

private def box21891_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_3_gram1_run0 0 0 2 4 (-142980736793981) false).map Grid.toRows)
private def box21891_3_gram1_left : Option (Grid 12) := box21891_3_gram1_leftRows.map Grid.ofRows
private theorem box21891_3_gram1_left_eq : splitChild? row21891Orientation.signs box21891_3_gram1_run0 0 0 2 4 (-142980736793981) false = box21891_3_gram1_left := by decide +kernel

private def box21891_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_3_gram1_run0 0 0 2 4 (-142980736793981) true).map Grid.toRows)
private def box21891_3_gram1_right : Option (Grid 12) := box21891_3_gram1_rightRows.map Grid.ofRows
private theorem box21891_3_gram1_right_eq : splitChild? row21891Orientation.signs box21891_3_gram1_run0 0 0 2 4 (-142980736793981) true = box21891_3_gram1_right := by decide +kernel

private def box21891_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_3_gram1_left.bind (run row21891Orientation.signs 5 0xa05150212174a142a042))).map Grid.toRows)
private def box21891_3_gram2_run0 : Option (Grid 12) := box21891_3_gram2_run0Rows.map Grid.ofRows
private theorem box21891_3_gram2_run0_eq : (box21891_3_gram1_left.bind (run row21891Orientation.signs 5 0xa05150212174a142a042)) = box21891_3_gram2_run0 := by decide +kernel

private theorem box21891_3_gram2_run : box21891_3_gram1_left.bind (run row21891Orientation.signs 5 0xa05150212174a142a042) = box21891_3_gram2_run0 :=
  box21891_3_gram2_run0_eq

def box21891_3_gram2 : Tree 12 := .close 5 0xa05150212174a142a042
private theorem box21891_3_gram2_checked : box21891_3_gram2.checkToFrom row21891Orientation.signs (fun _ => false) box21891_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box21891_3_gram2_run (by decide +kernel)

private def box21891_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_3_gram1_right.bind (run row21891Orientation.signs 2 0x7642a042))).map Grid.toRows)
private def box21891_3_gram3_run0 : Option (Grid 12) := box21891_3_gram3_run0Rows.map Grid.ofRows
private theorem box21891_3_gram3_run0_eq : (box21891_3_gram1_right.bind (run row21891Orientation.signs 2 0x7642a042)) = box21891_3_gram3_run0 := by decide +kernel

private theorem box21891_3_gram3_run : box21891_3_gram1_right.bind (run row21891Orientation.signs 2 0x7642a042) = box21891_3_gram3_run0 :=
  box21891_3_gram3_run0_eq

private def box21891_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_3_gram3_run0 0 0 1 2 (78904284245927) false).map Grid.toRows)
private def box21891_3_gram3_left : Option (Grid 12) := box21891_3_gram3_leftRows.map Grid.ofRows
private theorem box21891_3_gram3_left_eq : splitChild? row21891Orientation.signs box21891_3_gram3_run0 0 0 1 2 (78904284245927) false = box21891_3_gram3_left := by decide +kernel

private def box21891_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_3_gram3_run0 0 0 1 2 (78904284245927) true).map Grid.toRows)
private def box21891_3_gram3_right : Option (Grid 12) := box21891_3_gram3_rightRows.map Grid.ofRows
private theorem box21891_3_gram3_right_eq : splitChild? row21891Orientation.signs box21891_3_gram3_run0 0 0 1 2 (78904284245927) true = box21891_3_gram3_right := by decide +kernel

private def box21891_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_3_gram3_left.bind (run row21891Orientation.signs 16 0xa0517051a2403210a142a0512153a14253215021321021538032827132515321))).map Grid.toRows)
private def box21891_3_gram4_run0 : Option (Grid 12) := box21891_3_gram4_run0Rows.map Grid.ofRows
private theorem box21891_3_gram4_run0_eq : (box21891_3_gram3_left.bind (run row21891Orientation.signs 16 0xa0517051a2403210a142a0512153a14253215021321021538032827132515321)) = box21891_3_gram4_run0 := by decide +kernel

private theorem box21891_3_gram4_run : box21891_3_gram3_left.bind (run row21891Orientation.signs 16 0xa0517051a2403210a142a0512153a14253215021321021538032827132515321) = box21891_3_gram4_run0 :=
  box21891_3_gram4_run0_eq

private def box21891_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_3_gram4_run0 0 0 2 4 (-124215532756897) false).map Grid.toRows)
private def box21891_3_gram4_left : Option (Grid 12) := box21891_3_gram4_leftRows.map Grid.ofRows
private theorem box21891_3_gram4_left_eq : splitChild? row21891Orientation.signs box21891_3_gram4_run0 0 0 2 4 (-124215532756897) false = box21891_3_gram4_left := by decide +kernel

private def box21891_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_3_gram4_run0 0 0 2 4 (-124215532756897) true).map Grid.toRows)
private def box21891_3_gram4_right : Option (Grid 12) := box21891_3_gram4_rightRows.map Grid.ofRows
private theorem box21891_3_gram4_right_eq : splitChild? row21891Orientation.signs box21891_3_gram4_run0 0 0 2 4 (-124215532756897) true = box21891_3_gram4_right := by decide +kernel

private def box21891_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_3_gram4_left.bind (run row21891Orientation.signs 32 0x869098baa8b9a9b88096869363726072a8328671702163a0a9609860a24098ba86bab6a971a4a67461746072a8328671827198614031a321732180217021a960a760a64086bab6a971a4a67461749853914343a26072a8328532867182717021a960a7609460a940a6409540a24071a470a4a0514031a321a7609460706443a2867261726072a7627642a142a042704243515421a321a240))).map Grid.toRows)
private def box21891_3_gram5_run0 : Option (Grid 12) := box21891_3_gram5_run0Rows.map Grid.ofRows
private theorem box21891_3_gram5_run0_eq : (box21891_3_gram4_left.bind (run row21891Orientation.signs 32 0x869098baa8b9a9b88096869363726072a8328671702163a0a9609860a24098ba86bab6a971a4a67461746072a8328671827198614031a321732180217021a960a760a64086bab6a971a4a67461749853914343a26072a8328532867182717021a960a7609460a940a6409540a24071a470a4a0514031a321a7609460706443a2867261726072a7627642a142a042704243515421a321a240)) = box21891_3_gram5_run0 := by decide +kernel

private def box21891_3_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_3_gram5_run0.bind (run row21891Orientation.signs 32 0x869098baa8b9a9b88096869363726072a8328671702163a0a9609860a24098ba86bab6a971a4a67461746072a8328671827198614031a321732180217021a960a760a64086bab6a971a4a67461749853914343a26072a832))).map Grid.toRows)
private def box21891_3_gram5_run32 : Option (Grid 12) := box21891_3_gram5_run32Rows.map Grid.ofRows
private theorem box21891_3_gram5_run32_eq : (box21891_3_gram5_run0.bind (run row21891Orientation.signs 32 0x869098baa8b9a9b88096869363726072a8328671702163a0a9609860a24098ba86bab6a971a4a67461746072a8328671827198614031a321732180217021a960a760a64086bab6a971a4a67461749853914343a26072a832)) = box21891_3_gram5_run32 := by decide +kernel

private def box21891_3_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_3_gram5_run32.bind (run row21891Orientation.signs 12 0x869098baa8b9a9b88096869363726072a8328671702163a0))).map Grid.toRows)
private def box21891_3_gram5_run64 : Option (Grid 12) := box21891_3_gram5_run64Rows.map Grid.ofRows
private theorem box21891_3_gram5_run64_eq : (box21891_3_gram5_run32.bind (run row21891Orientation.signs 12 0x869098baa8b9a9b88096869363726072a8328671702163a0)) = box21891_3_gram5_run64 := by decide +kernel

private theorem box21891_3_gram5_run : box21891_3_gram4_left.bind (run row21891Orientation.signs 76 0x869098baa8b9a9b88096869363726072a8328671702163a0a9609860a24098ba86bab6a971a4a67461746072a8328671827198614031a321732180217021a960a760a64086bab6a971a4a67461749853914343a26072a8328532867182717021a960a7609460a940a6409540a24071a470a4a0514031a321a7609460706443a2867261726072a7627642a142a042704243515421a321a240) = box21891_3_gram5_run64 :=
  run_from_eq row21891Orientation.signs 32 44 0x869098baa8b9a9b88096869363726072a8328671702163a0a9609860a24098ba86bab6a971a4a67461746072a8328671827198614031a321732180217021a960a760a64086bab6a971a4a67461749853914343a26072a8328532867182717021a960a7609460a940a6409540a24071a470a4a0514031a321a7609460706443a2867261726072a7627642a142a042704243515421a321a240 box21891_3_gram5_run0_eq (run_from_eq row21891Orientation.signs 32 12 0x869098baa8b9a9b88096869363726072a8328671702163a0a9609860a24098ba86bab6a971a4a67461746072a8328671827198614031a321732180217021a960a760a64086bab6a971a4a67461749853914343a26072a832 box21891_3_gram5_run32_eq (box21891_3_gram5_run64_eq))

def box21891_3_gram5 : Tree 12 := .close 76 0x869098baa8b9a9b88096869363726072a8328671702163a0a9609860a24098ba86bab6a971a4a67461746072a8328671827198614031a321732180217021a960a760a64086bab6a971a4a67461749853914343a26072a8328532867182717021a960a7609460a940a6409540a24071a470a4a0514031a321a7609460706443a2867261726072a7627642a142a042704243515421a321a240
private theorem box21891_3_gram5_checked : box21891_3_gram5.checkToFrom row21891Orientation.signs (fun _ => false) box21891_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box21891_3_gram5_run (by decide +kernel)

private def box21891_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_3_gram4_right.bind (run row21891Orientation.signs 10 0x97647064607270219460437260727642a0427042))).map Grid.toRows)
private def box21891_3_gram6_run0 : Option (Grid 12) := box21891_3_gram6_run0Rows.map Grid.ofRows
private theorem box21891_3_gram6_run0_eq : (box21891_3_gram4_right.bind (run row21891Orientation.signs 10 0x97647064607270219460437260727642a0427042)) = box21891_3_gram6_run0 := by decide +kernel

private theorem box21891_3_gram6_run : box21891_3_gram4_right.bind (run row21891Orientation.signs 10 0x97647064607270219460437260727642a0427042) = box21891_3_gram6_run0 :=
  box21891_3_gram6_run0_eq

private def box21891_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_3_gram6_run0 0 0 1 2 (63275064930060) false).map Grid.toRows)
private def box21891_3_gram6_left : Option (Grid 12) := box21891_3_gram6_leftRows.map Grid.ofRows
private theorem box21891_3_gram6_left_eq : splitChild? row21891Orientation.signs box21891_3_gram6_run0 0 0 1 2 (63275064930060) false = box21891_3_gram6_left := by decide +kernel

private def box21891_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_3_gram6_run0 0 0 1 2 (63275064930060) true).map Grid.toRows)
private def box21891_3_gram6_right : Option (Grid 12) := box21891_3_gram6_rightRows.map Grid.ofRows
private theorem box21891_3_gram6_right_eq : splitChild? row21891Orientation.signs box21891_3_gram6_run0 0 0 1 2 (63275064930060) true = box21891_3_gram6_right := by decide +kernel

private def box21891_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_3_gram6_left.bind (run row21891Orientation.signs 32 0x98baa8b9a9b8a83298718271a3515321a9609760a64071647064a15497839853a253215395439143904361726072a34273427142543243513251405154315421a321732153214321702150213210))).map Grid.toRows)
private def box21891_3_gram7_run0 : Option (Grid 12) := box21891_3_gram7_run0Rows.map Grid.ofRows
private theorem box21891_3_gram7_run0_eq : (box21891_3_gram6_left.bind (run row21891Orientation.signs 32 0x98baa8b9a9b8a83298718271a3515321a9609760a64071647064a15497839853a253215395439143904361726072a34273427142543243513251405154315421a321732153214321702150213210)) = box21891_3_gram7_run0 := by decide +kernel

private def box21891_3_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_3_gram7_run0.bind (run row21891Orientation.signs 7 0x98baa8b9a9b8a83298718271a351))).map Grid.toRows)
private def box21891_3_gram7_run32 : Option (Grid 12) := box21891_3_gram7_run32Rows.map Grid.ofRows
private theorem box21891_3_gram7_run32_eq : (box21891_3_gram7_run0.bind (run row21891Orientation.signs 7 0x98baa8b9a9b8a83298718271a351)) = box21891_3_gram7_run32 := by decide +kernel

private theorem box21891_3_gram7_run : box21891_3_gram6_left.bind (run row21891Orientation.signs 39 0x98baa8b9a9b8a83298718271a3515321a9609760a64071647064a15497839853a253215395439143904361726072a34273427142543243513251405154315421a321732153214321702150213210) = box21891_3_gram7_run32 :=
  run_from_eq row21891Orientation.signs 32 7 0x98baa8b9a9b8a83298718271a3515321a9609760a64071647064a15497839853a253215395439143904361726072a34273427142543243513251405154315421a321732153214321702150213210 box21891_3_gram7_run0_eq (box21891_3_gram7_run32_eq)

def box21891_3_gram7 : Tree 12 := .close 39 0x98baa8b9a9b8a83298718271a3515321a9609760a64071647064a15497839853a253215395439143904361726072a34273427142543243513251405154315421a321732153214321702150213210
private theorem box21891_3_gram7_checked : box21891_3_gram7.checkToFrom row21891Orientation.signs (fun _ => false) box21891_3_gram6_left = true :=
  Tree.checkToFrom_close_eq box21891_3_gram7_run (by decide +kernel)

private def box21891_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_3_gram6_right.bind (run row21891Orientation.signs 32 0x71868176716461939183869098baa8b9a9b8986098baa8b98693986098baa8b98693a9609860a64098ba869360729861a821a960a64098ba86bab6a97064a2538671a051a821a321a960a6409163a2538672637261726072a342a14280328271a32173215321432170213210))).map Grid.toRows)
private def box21891_3_gram8_run0 : Option (Grid 12) := box21891_3_gram8_run0Rows.map Grid.ofRows
private theorem box21891_3_gram8_run0_eq : (box21891_3_gram6_right.bind (run row21891Orientation.signs 32 0x71868176716461939183869098baa8b9a9b8986098baa8b98693986098baa8b98693a9609860a64098ba869360729861a821a960a64098ba86bab6a97064a2538671a051a821a321a960a6409163a2538672637261726072a342a14280328271a32173215321432170213210)) = box21891_3_gram8_run0 := by decide +kernel

private def box21891_3_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_3_gram8_run0.bind (run row21891Orientation.signs 22 0x71868176716461939183869098baa8b9a9b8986098baa8b98693986098baa8b98693a9609860a64098ba8693))).map Grid.toRows)
private def box21891_3_gram8_run32 : Option (Grid 12) := box21891_3_gram8_run32Rows.map Grid.ofRows
private theorem box21891_3_gram8_run32_eq : (box21891_3_gram8_run0.bind (run row21891Orientation.signs 22 0x71868176716461939183869098baa8b9a9b8986098baa8b98693986098baa8b98693a9609860a64098ba8693)) = box21891_3_gram8_run32 := by decide +kernel

private theorem box21891_3_gram8_run : box21891_3_gram6_right.bind (run row21891Orientation.signs 54 0x71868176716461939183869098baa8b9a9b8986098baa8b98693986098baa8b98693a9609860a64098ba869360729861a821a960a64098ba86bab6a97064a2538671a051a821a321a960a6409163a2538672637261726072a342a14280328271a32173215321432170213210) = box21891_3_gram8_run32 :=
  run_from_eq row21891Orientation.signs 32 22 0x71868176716461939183869098baa8b9a9b8986098baa8b98693986098baa8b98693a9609860a64098ba869360729861a821a960a64098ba86bab6a97064a2538671a051a821a321a960a6409163a2538672637261726072a342a14280328271a32173215321432170213210 box21891_3_gram8_run0_eq (box21891_3_gram8_run32_eq)

def box21891_3_gram8 : Tree 12 := .close 54 0x71868176716461939183869098baa8b9a9b8986098baa8b98693986098baa8b98693a9609860a64098ba869360729861a821a960a64098ba86bab6a97064a2538671a051a821a321a960a6409163a2538672637261726072a342a14280328271a32173215321432170213210
private theorem box21891_3_gram8_checked : box21891_3_gram8.checkToFrom row21891Orientation.signs (fun _ => false) box21891_3_gram6_right = true :=
  Tree.checkToFrom_close_eq box21891_3_gram8_run (by decide +kernel)

def box21891_3_gram6 : Tree 12 := .split 10 0x97647064607270219460437260727642a0427042 1 2 (63275064930060) box21891_3_gram7 box21891_3_gram8
private theorem box21891_3_gram6_checked : box21891_3_gram6.checkToFrom row21891Orientation.signs (fun _ => false) box21891_3_gram4_right = true :=
  Tree.checkToFrom_split_eq box21891_3_gram6_run box21891_3_gram6_left_eq box21891_3_gram6_right_eq box21891_3_gram7_checked box21891_3_gram8_checked

def box21891_3_gram4 : Tree 12 := .split 16 0xa0517051a2403210a142a0512153a14253215021321021538032827132515321 2 4 (-124215532756897) box21891_3_gram5 box21891_3_gram6
private theorem box21891_3_gram4_checked : box21891_3_gram4.checkToFrom row21891Orientation.signs (fun _ => false) box21891_3_gram3_left = true :=
  Tree.checkToFrom_split_eq box21891_3_gram4_run box21891_3_gram4_left_eq box21891_3_gram4_right_eq box21891_3_gram5_checked box21891_3_gram6_checked

private def box21891_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_3_gram3_right.bind (run row21891Orientation.signs 32 0xb2a6b283b3a2b6a9b2a6b283b3a2a940b6a9b2a6a674a253a732a96094603210b6a9a674a2536072a7328032a051a34182314031a32173215321432170215021a9602130321071a44372a732a3217321213032107064a253a051a341432121303210a1427051502121303210))).map Grid.toRows)
private def box21891_3_gram9_run0 : Option (Grid 12) := box21891_3_gram9_run0Rows.map Grid.ofRows
private theorem box21891_3_gram9_run0_eq : (box21891_3_gram3_right.bind (run row21891Orientation.signs 32 0xb2a6b283b3a2b6a9b2a6b283b3a2a940b6a9b2a6a674a253a732a96094603210b6a9a674a2536072a7328032a051a34182314031a32173215321432170215021a9602130321071a44372a732a3217321213032107064a253a051a341432121303210a1427051502121303210)) = box21891_3_gram9_run0 := by decide +kernel

private def box21891_3_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_3_gram9_run0.bind (run row21891Orientation.signs 22 0xb2a6b283b3a2b6a9b2a6b283b3a2a940b6a9b2a6a674a253a732a96094603210b6a9a674a2536072a7328032))).map Grid.toRows)
private def box21891_3_gram9_run32 : Option (Grid 12) := box21891_3_gram9_run32Rows.map Grid.ofRows
private theorem box21891_3_gram9_run32_eq : (box21891_3_gram9_run0.bind (run row21891Orientation.signs 22 0xb2a6b283b3a2b6a9b2a6b283b3a2a940b6a9b2a6a674a253a732a96094603210b6a9a674a2536072a7328032)) = box21891_3_gram9_run32 := by decide +kernel

private theorem box21891_3_gram9_run : box21891_3_gram3_right.bind (run row21891Orientation.signs 54 0xb2a6b283b3a2b6a9b2a6b283b3a2a940b6a9b2a6a674a253a732a96094603210b6a9a674a2536072a7328032a051a34182314031a32173215321432170215021a9602130321071a44372a732a3217321213032107064a253a051a341432121303210a1427051502121303210) = box21891_3_gram9_run32 :=
  run_from_eq row21891Orientation.signs 32 22 0xb2a6b283b3a2b6a9b2a6b283b3a2a940b6a9b2a6a674a253a732a96094603210b6a9a674a2536072a7328032a051a34182314031a32173215321432170215021a9602130321071a44372a732a3217321213032107064a253a051a341432121303210a1427051502121303210 box21891_3_gram9_run0_eq (box21891_3_gram9_run32_eq)

private def box21891_3_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_3_gram9_run32 0 0 2 4 (-124215532756897) false).map Grid.toRows)
private def box21891_3_gram9_left : Option (Grid 12) := box21891_3_gram9_leftRows.map Grid.ofRows
private theorem box21891_3_gram9_left_eq : splitChild? row21891Orientation.signs box21891_3_gram9_run32 0 0 2 4 (-124215532756897) false = box21891_3_gram9_left := by decide +kernel

private def box21891_3_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_3_gram9_run32 0 0 2 4 (-124215532756897) true).map Grid.toRows)
private def box21891_3_gram9_right : Option (Grid 12) := box21891_3_gram9_rightRows.map Grid.ofRows
private theorem box21891_3_gram9_right_eq : splitChild? row21891Orientation.signs box21891_3_gram9_run32 0 0 2 4 (-124215532756897) true = box21891_3_gram9_right := by decide +kernel

private def box21891_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_3_gram9_left.bind (run row21891Orientation.signs 1 0xa142))).map Grid.toRows)
private def box21891_3_gram10_run0 : Option (Grid 12) := box21891_3_gram10_run0Rows.map Grid.ofRows
private theorem box21891_3_gram10_run0_eq : (box21891_3_gram9_left.bind (run row21891Orientation.signs 1 0xa142)) = box21891_3_gram10_run0 := by decide +kernel

private theorem box21891_3_gram10_run : box21891_3_gram9_left.bind (run row21891Orientation.signs 1 0xa142) = box21891_3_gram10_run0 :=
  box21891_3_gram10_run0_eq

def box21891_3_gram10 : Tree 12 := .close 1 0xa142
private theorem box21891_3_gram10_checked : box21891_3_gram10.checkToFrom row21891Orientation.signs (fun _ => false) box21891_3_gram9_left = true :=
  Tree.checkToFrom_close_eq box21891_3_gram10_run (by decide +kernel)

private def box21891_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_3_gram9_right.bind (run row21891Orientation.signs 15 0x63b9b396b693b3a2b6a0b2a6a674b283b083b3a263726072a76276427042))).map Grid.toRows)
private def box21891_3_gram11_run0 : Option (Grid 12) := box21891_3_gram11_run0Rows.map Grid.ofRows
private theorem box21891_3_gram11_run0_eq : (box21891_3_gram9_right.bind (run row21891Orientation.signs 15 0x63b9b396b693b3a2b6a0b2a6a674b283b083b3a263726072a76276427042)) = box21891_3_gram11_run0 := by decide +kernel

private theorem box21891_3_gram11_run : box21891_3_gram9_right.bind (run row21891Orientation.signs 15 0x63b9b396b693b3a2b6a0b2a6a674b283b083b3a263726072a76276427042) = box21891_3_gram11_run0 :=
  box21891_3_gram11_run0_eq

def box21891_3_gram11 : Tree 12 := .close 15 0x63b9b396b693b3a2b6a0b2a6a674b283b083b3a263726072a76276427042
private theorem box21891_3_gram11_checked : box21891_3_gram11.checkToFrom row21891Orientation.signs (fun _ => false) box21891_3_gram9_right = true :=
  Tree.checkToFrom_close_eq box21891_3_gram11_run (by decide +kernel)

def box21891_3_gram9 : Tree 12 := .split 54 0xb2a6b283b3a2b6a9b2a6b283b3a2a940b6a9b2a6a674a253a732a96094603210b6a9a674a2536072a7328032a051a34182314031a32173215321432170215021a9602130321071a44372a732a3217321213032107064a253a051a341432121303210a1427051502121303210 2 4 (-124215532756897) box21891_3_gram10 box21891_3_gram11
private theorem box21891_3_gram9_checked : box21891_3_gram9.checkToFrom row21891Orientation.signs (fun _ => false) box21891_3_gram3_right = true :=
  Tree.checkToFrom_split_eq box21891_3_gram9_run box21891_3_gram9_left_eq box21891_3_gram9_right_eq box21891_3_gram10_checked box21891_3_gram11_checked

def box21891_3_gram3 : Tree 12 := .split 2 0x7642a042 1 2 (78904284245927) box21891_3_gram4 box21891_3_gram9
private theorem box21891_3_gram3_checked : box21891_3_gram3.checkToFrom row21891Orientation.signs (fun _ => false) box21891_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box21891_3_gram3_run box21891_3_gram3_left_eq box21891_3_gram3_right_eq box21891_3_gram4_checked box21891_3_gram9_checked

def box21891_3_gram1 : Tree 12 := .split 6 0x2153a34132102153a1422130 2 4 (-142980736793981) box21891_3_gram2 box21891_3_gram3
theorem box21891_3_gram1_checked : box21891_3_gram1.checkToFrom row21891Orientation.signs (fun _ => false) box21891_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box21891_3_gram1_run box21891_3_gram1_left_eq box21891_3_gram1_right_eq box21891_3_gram2_checked box21891_3_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
