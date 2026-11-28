module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part79.Row21891Box04.Bounds

/-! # Gram checks for row 21891 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21891_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_4_gram0_left.bind (run row21891Orientation.signs 5 0x2153a34132102153a142))).map Grid.toRows)
private def box21891_4_gram1_run0 : Option (Grid 12) := box21891_4_gram1_run0Rows.map Grid.ofRows
private theorem box21891_4_gram1_run0_eq : (box21891_4_gram0_left.bind (run row21891Orientation.signs 5 0x2153a34132102153a142)) = box21891_4_gram1_run0 := by decide +kernel

private theorem box21891_4_gram1_run : box21891_4_gram0_left.bind (run row21891Orientation.signs 5 0x2153a34132102153a142) = box21891_4_gram1_run0 :=
  box21891_4_gram1_run0_eq

private def box21891_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_4_gram1_run0 0 0 2 4 (-142004345128277) false).map Grid.toRows)
private def box21891_4_gram1_left : Option (Grid 12) := box21891_4_gram1_leftRows.map Grid.ofRows
private theorem box21891_4_gram1_left_eq : splitChild? row21891Orientation.signs box21891_4_gram1_run0 0 0 2 4 (-142004345128277) false = box21891_4_gram1_left := by decide +kernel

private def box21891_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_4_gram1_run0 0 0 2 4 (-142004345128277) true).map Grid.toRows)
private def box21891_4_gram1_right : Option (Grid 12) := box21891_4_gram1_rightRows.map Grid.ofRows
private theorem box21891_4_gram1_right_eq : splitChild? row21891Orientation.signs box21891_4_gram1_run0 0 0 2 4 (-142004345128277) true = box21891_4_gram1_right := by decide +kernel

private def box21891_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_4_gram1_left.bind (run row21891Orientation.signs 5 0xa05150212174a142a042))).map Grid.toRows)
private def box21891_4_gram2_run0 : Option (Grid 12) := box21891_4_gram2_run0Rows.map Grid.ofRows
private theorem box21891_4_gram2_run0_eq : (box21891_4_gram1_left.bind (run row21891Orientation.signs 5 0xa05150212174a142a042)) = box21891_4_gram2_run0 := by decide +kernel

private theorem box21891_4_gram2_run : box21891_4_gram1_left.bind (run row21891Orientation.signs 5 0xa05150212174a142a042) = box21891_4_gram2_run0 :=
  box21891_4_gram2_run0_eq

def box21891_4_gram2 : Tree 12 := .close 5 0xa05150212174a142a042
private theorem box21891_4_gram2_checked : box21891_4_gram2.checkToFrom row21891Orientation.signs (fun _ => false) box21891_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box21891_4_gram2_run (by decide +kernel)

private def box21891_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_4_gram1_right.bind (run row21891Orientation.signs 1 0x7642))).map Grid.toRows)
private def box21891_4_gram3_run0 : Option (Grid 12) := box21891_4_gram3_run0Rows.map Grid.ofRows
private theorem box21891_4_gram3_run0_eq : (box21891_4_gram1_right.bind (run row21891Orientation.signs 1 0x7642)) = box21891_4_gram3_run0 := by decide +kernel

private theorem box21891_4_gram3_run : box21891_4_gram1_right.bind (run row21891Orientation.signs 1 0x7642) = box21891_4_gram3_run0 :=
  box21891_4_gram3_run0_eq

private def box21891_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_4_gram3_run0 0 0 1 2 (79668710669709) false).map Grid.toRows)
private def box21891_4_gram3_left : Option (Grid 12) := box21891_4_gram3_leftRows.map Grid.ofRows
private theorem box21891_4_gram3_left_eq : splitChild? row21891Orientation.signs box21891_4_gram3_run0 0 0 1 2 (79668710669709) false = box21891_4_gram3_left := by decide +kernel

private def box21891_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_4_gram3_run0 0 0 1 2 (79668710669709) true).map Grid.toRows)
private def box21891_4_gram3_right : Option (Grid 12) := box21891_4_gram3_rightRows.map Grid.ofRows
private theorem box21891_4_gram3_right_eq : splitChild? row21891Orientation.signs box21891_4_gram3_run0 0 0 1 2 (79668710669709) true = box21891_4_gram3_right := by decide +kernel

private def box21891_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_4_gram3_left.bind (run row21891Orientation.signs 17 0x75328271a0517051a2402153a142a051532132102153532132102153325153215021))).map Grid.toRows)
private def box21891_4_gram4_run0 : Option (Grid 12) := box21891_4_gram4_run0Rows.map Grid.ofRows
private theorem box21891_4_gram4_run0_eq : (box21891_4_gram3_left.bind (run row21891Orientation.signs 17 0x75328271a0517051a2402153a142a051532132102153532132102153325153215021)) = box21891_4_gram4_run0 := by decide +kernel

private theorem box21891_4_gram4_run : box21891_4_gram3_left.bind (run row21891Orientation.signs 17 0x75328271a0517051a2402153a142a051532132102153532132102153325153215021) = box21891_4_gram4_run0 :=
  box21891_4_gram4_run0_eq

private def box21891_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_4_gram4_run0 0 0 2 4 (-123900043704210) false).map Grid.toRows)
private def box21891_4_gram4_left : Option (Grid 12) := box21891_4_gram4_leftRows.map Grid.ofRows
private theorem box21891_4_gram4_left_eq : splitChild? row21891Orientation.signs box21891_4_gram4_run0 0 0 2 4 (-123900043704210) false = box21891_4_gram4_left := by decide +kernel

private def box21891_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_4_gram4_run0 0 0 2 4 (-123900043704210) true).map Grid.toRows)
private def box21891_4_gram4_right : Option (Grid 12) := box21891_4_gram4_rightRows.map Grid.ofRows
private theorem box21891_4_gram4_right_eq : splitChild? row21891Orientation.signs box21891_4_gram4_run0 0 0 2 4 (-123900043704210) true = box21891_4_gram4_right := by decide +kernel

private def box21891_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_4_gram4_left.bind (run row21891Orientation.signs 32 0x97819871976098baa8b9a9b897839173607298717021a96098ba71a4a674978391436072a8328271986173217021a960a7609760946086bab6a971a4a67461749853914343a26072a8328532867182714031a3217021a7609460a940a6409540a24071a470a443a26072a05170514031a321a960a760946061749764706443a2867261726072a7627642a142a04243515421a321a240))).map Grid.toRows)
private def box21891_4_gram5_run0 : Option (Grid 12) := box21891_4_gram5_run0Rows.map Grid.ofRows
private theorem box21891_4_gram5_run0_eq : (box21891_4_gram4_left.bind (run row21891Orientation.signs 32 0x97819871976098baa8b9a9b897839173607298717021a96098ba71a4a674978391436072a8328271986173217021a960a7609760946086bab6a971a4a67461749853914343a26072a8328532867182714031a3217021a7609460a940a6409540a24071a470a443a26072a05170514031a321a960a760946061749764706443a2867261726072a7627642a142a04243515421a321a240)) = box21891_4_gram5_run0 := by decide +kernel

private def box21891_4_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_4_gram5_run0.bind (run row21891Orientation.signs 32 0x97819871976098baa8b9a9b897839173607298717021a96098ba71a4a674978391436072a8328271986173217021a960a7609760946086bab6a971a4a67461749853914343a26072a8328532867182714031a3217021))).map Grid.toRows)
private def box21891_4_gram5_run32 : Option (Grid 12) := box21891_4_gram5_run32Rows.map Grid.ofRows
private theorem box21891_4_gram5_run32_eq : (box21891_4_gram5_run0.bind (run row21891Orientation.signs 32 0x97819871976098baa8b9a9b897839173607298717021a96098ba71a4a674978391436072a8328271986173217021a960a7609760946086bab6a971a4a67461749853914343a26072a8328532867182714031a3217021)) = box21891_4_gram5_run32 := by decide +kernel

private def box21891_4_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_4_gram5_run32.bind (run row21891Orientation.signs 11 0x97819871976098baa8b9a9b897839173607298717021))).map Grid.toRows)
private def box21891_4_gram5_run64 : Option (Grid 12) := box21891_4_gram5_run64Rows.map Grid.ofRows
private theorem box21891_4_gram5_run64_eq : (box21891_4_gram5_run32.bind (run row21891Orientation.signs 11 0x97819871976098baa8b9a9b897839173607298717021)) = box21891_4_gram5_run64 := by decide +kernel

private theorem box21891_4_gram5_run : box21891_4_gram4_left.bind (run row21891Orientation.signs 75 0x97819871976098baa8b9a9b897839173607298717021a96098ba71a4a674978391436072a8328271986173217021a960a7609760946086bab6a971a4a67461749853914343a26072a8328532867182714031a3217021a7609460a940a6409540a24071a470a443a26072a05170514031a321a960a760946061749764706443a2867261726072a7627642a142a04243515421a321a240) = box21891_4_gram5_run64 :=
  run_from_eq row21891Orientation.signs 32 43 0x97819871976098baa8b9a9b897839173607298717021a96098ba71a4a674978391436072a8328271986173217021a960a7609760946086bab6a971a4a67461749853914343a26072a8328532867182714031a3217021a7609460a940a6409540a24071a470a443a26072a05170514031a321a960a760946061749764706443a2867261726072a7627642a142a04243515421a321a240 box21891_4_gram5_run0_eq (run_from_eq row21891Orientation.signs 32 11 0x97819871976098baa8b9a9b897839173607298717021a96098ba71a4a674978391436072a8328271986173217021a960a7609760946086bab6a971a4a67461749853914343a26072a8328532867182714031a3217021 box21891_4_gram5_run32_eq (box21891_4_gram5_run64_eq))

def box21891_4_gram5 : Tree 12 := .close 75 0x97819871976098baa8b9a9b897839173607298717021a96098ba71a4a674978391436072a8328271986173217021a960a7609760946086bab6a971a4a67461749853914343a26072a8328532867182714031a3217021a7609460a940a6409540a24071a470a443a26072a05170514031a321a960a760946061749764706443a2867261726072a7627642a142a04243515421a321a240
private theorem box21891_4_gram5_checked : box21891_4_gram5.checkToFrom row21891Orientation.signs (fun _ => false) box21891_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box21891_4_gram5_run (by decide +kernel)

private def box21891_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_4_gram4_right.bind (run row21891Orientation.signs 9 0x9764946070646072702143727642a0427042))).map Grid.toRows)
private def box21891_4_gram6_run0 : Option (Grid 12) := box21891_4_gram6_run0Rows.map Grid.ofRows
private theorem box21891_4_gram6_run0_eq : (box21891_4_gram4_right.bind (run row21891Orientation.signs 9 0x9764946070646072702143727642a0427042)) = box21891_4_gram6_run0 := by decide +kernel

private theorem box21891_4_gram6_run : box21891_4_gram4_right.bind (run row21891Orientation.signs 9 0x9764946070646072702143727642a0427042) = box21891_4_gram6_run0 :=
  box21891_4_gram6_run0_eq

private def box21891_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_4_gram6_run0 0 0 1 2 (64099544533131) false).map Grid.toRows)
private def box21891_4_gram6_left : Option (Grid 12) := box21891_4_gram6_leftRows.map Grid.ofRows
private theorem box21891_4_gram6_left_eq : splitChild? row21891Orientation.signs box21891_4_gram6_run0 0 0 1 2 (64099544533131) false = box21891_4_gram6_left := by decide +kernel

private def box21891_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_4_gram6_run0 0 0 1 2 (64099544533131) true).map Grid.toRows)
private def box21891_4_gram6_right : Option (Grid 12) := box21891_4_gram6_rightRows.map Grid.ofRows
private theorem box21891_4_gram6_right_eq : splitChild? row21891Orientation.signs box21891_4_gram6_run0 0 0 1 2 (64099544533131) true = box21891_4_gram6_right := by decide +kernel

private def box21891_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_4_gram6_left.bind (run row21891Orientation.signs 32 0x98baa8b9a9b8a83298718271a3515321a9609760a6402130321071647064a15497839853a253215395439143904361726072a342734271428532543270328271a35143513251405154315421a32173215321432150213210))).map Grid.toRows)
private def box21891_4_gram7_run0 : Option (Grid 12) := box21891_4_gram7_run0Rows.map Grid.ofRows
private theorem box21891_4_gram7_run0_eq : (box21891_4_gram6_left.bind (run row21891Orientation.signs 32 0x98baa8b9a9b8a83298718271a3515321a9609760a6402130321071647064a15497839853a253215395439143904361726072a342734271428532543270328271a35143513251405154315421a32173215321432150213210)) = box21891_4_gram7_run0 := by decide +kernel

private def box21891_4_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_4_gram7_run0.bind (run row21891Orientation.signs 12 0x98baa8b9a9b8a83298718271a3515321a9609760a6402130))).map Grid.toRows)
private def box21891_4_gram7_run32 : Option (Grid 12) := box21891_4_gram7_run32Rows.map Grid.ofRows
private theorem box21891_4_gram7_run32_eq : (box21891_4_gram7_run0.bind (run row21891Orientation.signs 12 0x98baa8b9a9b8a83298718271a3515321a9609760a6402130)) = box21891_4_gram7_run32 := by decide +kernel

private theorem box21891_4_gram7_run : box21891_4_gram6_left.bind (run row21891Orientation.signs 44 0x98baa8b9a9b8a83298718271a3515321a9609760a6402130321071647064a15497839853a253215395439143904361726072a342734271428532543270328271a35143513251405154315421a32173215321432150213210) = box21891_4_gram7_run32 :=
  run_from_eq row21891Orientation.signs 32 12 0x98baa8b9a9b8a83298718271a3515321a9609760a6402130321071647064a15497839853a253215395439143904361726072a342734271428532543270328271a35143513251405154315421a32173215321432150213210 box21891_4_gram7_run0_eq (box21891_4_gram7_run32_eq)

def box21891_4_gram7 : Tree 12 := .close 44 0x98baa8b9a9b8a83298718271a3515321a9609760a6402130321071647064a15497839853a253215395439143904361726072a342734271428532543270328271a35143513251405154315421a32173215321432150213210
private theorem box21891_4_gram7_checked : box21891_4_gram7.checkToFrom row21891Orientation.signs (fun _ => false) box21891_4_gram6_left = true :=
  Tree.checkToFrom_close_eq box21891_4_gram7_run (by decide +kernel)

private def box21891_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_4_gram6_right.bind (run row21891Orientation.signs 32 0x61979187716461939183978197219860976098baa8b9a9b88693928391839083a821986098baa8b98693a960986098baa8b9a6748693986098ba8693a253a7329861a821a321a96098baa6748693a2536072a7329861a821a321a96098ba86bab6a9a6747064a2536072a7328671a051a821a321a960a64070649163a2538672637261726072a342a14280328271a32173215321432170213210))).map Grid.toRows)
private def box21891_4_gram8_run0 : Option (Grid 12) := box21891_4_gram8_run0Rows.map Grid.ofRows
private theorem box21891_4_gram8_run0_eq : (box21891_4_gram6_right.bind (run row21891Orientation.signs 32 0x61979187716461939183978197219860976098baa8b9a9b88693928391839083a821986098baa8b98693a960986098baa8b9a6748693986098ba8693a253a7329861a821a321a96098baa6748693a2536072a7329861a821a321a96098ba86bab6a9a6747064a2536072a7328671a051a821a321a960a64070649163a2538672637261726072a342a14280328271a32173215321432170213210)) = box21891_4_gram8_run0 := by decide +kernel

private def box21891_4_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_4_gram8_run0.bind (run row21891Orientation.signs 32 0x61979187716461939183978197219860976098baa8b9a9b88693928391839083a821986098baa8b98693a960986098baa8b9a6748693986098ba8693a253a7329861a821a321a96098baa6748693a2536072a7329861a821a321))).map Grid.toRows)
private def box21891_4_gram8_run32 : Option (Grid 12) := box21891_4_gram8_run32Rows.map Grid.ofRows
private theorem box21891_4_gram8_run32_eq : (box21891_4_gram8_run0.bind (run row21891Orientation.signs 32 0x61979187716461939183978197219860976098baa8b9a9b88693928391839083a821986098baa8b98693a960986098baa8b9a6748693986098ba8693a253a7329861a821a321a96098baa6748693a2536072a7329861a821a321)) = box21891_4_gram8_run32 := by decide +kernel

private def box21891_4_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_4_gram8_run32.bind (run row21891Orientation.signs 13 0x61979187716461939183978197219860976098baa8b9a9b88693))).map Grid.toRows)
private def box21891_4_gram8_run64 : Option (Grid 12) := box21891_4_gram8_run64Rows.map Grid.ofRows
private theorem box21891_4_gram8_run64_eq : (box21891_4_gram8_run32.bind (run row21891Orientation.signs 13 0x61979187716461939183978197219860976098baa8b9a9b88693)) = box21891_4_gram8_run64 := by decide +kernel

private theorem box21891_4_gram8_run : box21891_4_gram6_right.bind (run row21891Orientation.signs 77 0x61979187716461939183978197219860976098baa8b9a9b88693928391839083a821986098baa8b98693a960986098baa8b9a6748693986098ba8693a253a7329861a821a321a96098baa6748693a2536072a7329861a821a321a96098ba86bab6a9a6747064a2536072a7328671a051a821a321a960a64070649163a2538672637261726072a342a14280328271a32173215321432170213210) = box21891_4_gram8_run64 :=
  run_from_eq row21891Orientation.signs 32 45 0x61979187716461939183978197219860976098baa8b9a9b88693928391839083a821986098baa8b98693a960986098baa8b9a6748693986098ba8693a253a7329861a821a321a96098baa6748693a2536072a7329861a821a321a96098ba86bab6a9a6747064a2536072a7328671a051a821a321a960a64070649163a2538672637261726072a342a14280328271a32173215321432170213210 box21891_4_gram8_run0_eq (run_from_eq row21891Orientation.signs 32 13 0x61979187716461939183978197219860976098baa8b9a9b88693928391839083a821986098baa8b98693a960986098baa8b9a6748693986098ba8693a253a7329861a821a321a96098baa6748693a2536072a7329861a821a321 box21891_4_gram8_run32_eq (box21891_4_gram8_run64_eq))

def box21891_4_gram8 : Tree 12 := .close 77 0x61979187716461939183978197219860976098baa8b9a9b88693928391839083a821986098baa8b98693a960986098baa8b9a6748693986098ba8693a253a7329861a821a321a96098baa6748693a2536072a7329861a821a321a96098ba86bab6a9a6747064a2536072a7328671a051a821a321a960a64070649163a2538672637261726072a342a14280328271a32173215321432170213210
private theorem box21891_4_gram8_checked : box21891_4_gram8.checkToFrom row21891Orientation.signs (fun _ => false) box21891_4_gram6_right = true :=
  Tree.checkToFrom_close_eq box21891_4_gram8_run (by decide +kernel)

def box21891_4_gram6 : Tree 12 := .split 9 0x9764946070646072702143727642a0427042 1 2 (64099544533131) box21891_4_gram7 box21891_4_gram8
private theorem box21891_4_gram6_checked : box21891_4_gram6.checkToFrom row21891Orientation.signs (fun _ => false) box21891_4_gram4_right = true :=
  Tree.checkToFrom_split_eq box21891_4_gram6_run box21891_4_gram6_left_eq box21891_4_gram6_right_eq box21891_4_gram7_checked box21891_4_gram8_checked

def box21891_4_gram4 : Tree 12 := .split 17 0x75328271a0517051a2402153a142a051532132102153532132102153325153215021 2 4 (-123900043704210) box21891_4_gram5 box21891_4_gram6
private theorem box21891_4_gram4_checked : box21891_4_gram4.checkToFrom row21891Orientation.signs (fun _ => false) box21891_4_gram3_left = true :=
  Tree.checkToFrom_split_eq box21891_4_gram4_run box21891_4_gram4_left_eq box21891_4_gram4_right_eq box21891_4_gram5_checked box21891_4_gram6_checked

private def box21891_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_4_gram3_right.bind (run row21891Orientation.signs 32 0xb6a9b2a6b283b3a2a940b6a9b2a6a821a9609460b6a9a674b283a253b3a26072a73280328271a34182314031732143217021a9603210b2a671a4a6747064a25343726072a732a051a341a3217321532143217021502121303210b6a9a940213032107064a2537032a051a3414321502121303210a14221303210))).map Grid.toRows)
private def box21891_4_gram9_run0 : Option (Grid 12) := box21891_4_gram9_run0Rows.map Grid.ofRows
private theorem box21891_4_gram9_run0_eq : (box21891_4_gram3_right.bind (run row21891Orientation.signs 32 0xb6a9b2a6b283b3a2a940b6a9b2a6a821a9609460b6a9a674b283a253b3a26072a73280328271a34182314031732143217021a9603210b2a671a4a6747064a25343726072a732a051a341a3217321532143217021502121303210b6a9a940213032107064a2537032a051a3414321502121303210a14221303210)) = box21891_4_gram9_run0 := by decide +kernel

private def box21891_4_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_4_gram9_run0.bind (run row21891Orientation.signs 29 0xb6a9b2a6b283b3a2a940b6a9b2a6a821a9609460b6a9a674b283a253b3a26072a73280328271a34182314031732143217021a9603210b2a671a4))).map Grid.toRows)
private def box21891_4_gram9_run32 : Option (Grid 12) := box21891_4_gram9_run32Rows.map Grid.ofRows
private theorem box21891_4_gram9_run32_eq : (box21891_4_gram9_run0.bind (run row21891Orientation.signs 29 0xb6a9b2a6b283b3a2a940b6a9b2a6a821a9609460b6a9a674b283a253b3a26072a73280328271a34182314031732143217021a9603210b2a671a4)) = box21891_4_gram9_run32 := by decide +kernel

private theorem box21891_4_gram9_run : box21891_4_gram3_right.bind (run row21891Orientation.signs 61 0xb6a9b2a6b283b3a2a940b6a9b2a6a821a9609460b6a9a674b283a253b3a26072a73280328271a34182314031732143217021a9603210b2a671a4a6747064a25343726072a732a051a341a3217321532143217021502121303210b6a9a940213032107064a2537032a051a3414321502121303210a14221303210) = box21891_4_gram9_run32 :=
  run_from_eq row21891Orientation.signs 32 29 0xb6a9b2a6b283b3a2a940b6a9b2a6a821a9609460b6a9a674b283a253b3a26072a73280328271a34182314031732143217021a9603210b2a671a4a6747064a25343726072a732a051a341a3217321532143217021502121303210b6a9a940213032107064a2537032a051a3414321502121303210a14221303210 box21891_4_gram9_run0_eq (box21891_4_gram9_run32_eq)

private def box21891_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_4_gram9_run32 0 0 2 4 (-123900043704210) false).map Grid.toRows)
private def box21891_4_gram9_left : Option (Grid 12) := box21891_4_gram9_leftRows.map Grid.ofRows
private theorem box21891_4_gram9_left_eq : splitChild? row21891Orientation.signs box21891_4_gram9_run32 0 0 2 4 (-123900043704210) false = box21891_4_gram9_left := by decide +kernel

private def box21891_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21891Orientation.signs box21891_4_gram9_run32 0 0 2 4 (-123900043704210) true).map Grid.toRows)
private def box21891_4_gram9_right : Option (Grid 12) := box21891_4_gram9_rightRows.map Grid.ofRows
private theorem box21891_4_gram9_right_eq : splitChild? row21891Orientation.signs box21891_4_gram9_run32 0 0 2 4 (-123900043704210) true = box21891_4_gram9_right := by decide +kernel

private def box21891_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_4_gram9_left.bind (run row21891Orientation.signs 1 0xa142))).map Grid.toRows)
private def box21891_4_gram10_run0 : Option (Grid 12) := box21891_4_gram10_run0Rows.map Grid.ofRows
private theorem box21891_4_gram10_run0_eq : (box21891_4_gram9_left.bind (run row21891Orientation.signs 1 0xa142)) = box21891_4_gram10_run0 := by decide +kernel

private theorem box21891_4_gram10_run : box21891_4_gram9_left.bind (run row21891Orientation.signs 1 0xa142) = box21891_4_gram10_run0 :=
  box21891_4_gram10_run0_eq

def box21891_4_gram10 : Tree 12 := .close 1 0xa142
private theorem box21891_4_gram10_checked : box21891_4_gram10.checkToFrom row21891Orientation.signs (fun _ => false) box21891_4_gram9_left = true :=
  Tree.checkToFrom_close_eq box21891_4_gram10_run (by decide +kernel)

private def box21891_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21891_4_gram9_right.bind (run row21891Orientation.signs 32 0xb086b0a46072867140317021b6a0b4a0b690b4906190b460946086bab6a9a9b6b0a671a4a67470648693b0839163b3a26372437261726072a7627642a0427042))).map Grid.toRows)
private def box21891_4_gram11_run0 : Option (Grid 12) := box21891_4_gram11_run0Rows.map Grid.ofRows
private theorem box21891_4_gram11_run0_eq : (box21891_4_gram9_right.bind (run row21891Orientation.signs 32 0xb086b0a46072867140317021b6a0b4a0b690b4906190b460946086bab6a9a9b6b0a671a4a67470648693b0839163b3a26372437261726072a7627642a0427042)) = box21891_4_gram11_run0 := by decide +kernel

private theorem box21891_4_gram11_run : box21891_4_gram9_right.bind (run row21891Orientation.signs 32 0xb086b0a46072867140317021b6a0b4a0b690b4906190b460946086bab6a9a9b6b0a671a4a67470648693b0839163b3a26372437261726072a7627642a0427042) = box21891_4_gram11_run0 :=
  box21891_4_gram11_run0_eq

def box21891_4_gram11 : Tree 12 := .close 32 0xb086b0a46072867140317021b6a0b4a0b690b4906190b460946086bab6a9a9b6b0a671a4a67470648693b0839163b3a26372437261726072a7627642a0427042
private theorem box21891_4_gram11_checked : box21891_4_gram11.checkToFrom row21891Orientation.signs (fun _ => false) box21891_4_gram9_right = true :=
  Tree.checkToFrom_close_eq box21891_4_gram11_run (by decide +kernel)

def box21891_4_gram9 : Tree 12 := .split 61 0xb6a9b2a6b283b3a2a940b6a9b2a6a821a9609460b6a9a674b283a253b3a26072a73280328271a34182314031732143217021a9603210b2a671a4a6747064a25343726072a732a051a341a3217321532143217021502121303210b6a9a940213032107064a2537032a051a3414321502121303210a14221303210 2 4 (-123900043704210) box21891_4_gram10 box21891_4_gram11
private theorem box21891_4_gram9_checked : box21891_4_gram9.checkToFrom row21891Orientation.signs (fun _ => false) box21891_4_gram3_right = true :=
  Tree.checkToFrom_split_eq box21891_4_gram9_run box21891_4_gram9_left_eq box21891_4_gram9_right_eq box21891_4_gram10_checked box21891_4_gram11_checked

def box21891_4_gram3 : Tree 12 := .split 1 0x7642 1 2 (79668710669709) box21891_4_gram4 box21891_4_gram9
private theorem box21891_4_gram3_checked : box21891_4_gram3.checkToFrom row21891Orientation.signs (fun _ => false) box21891_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box21891_4_gram3_run box21891_4_gram3_left_eq box21891_4_gram3_right_eq box21891_4_gram4_checked box21891_4_gram9_checked

def box21891_4_gram1 : Tree 12 := .split 5 0x2153a34132102153a142 2 4 (-142004345128277) box21891_4_gram2 box21891_4_gram3
theorem box21891_4_gram1_checked : box21891_4_gram1.checkToFrom row21891Orientation.signs (fun _ => false) box21891_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box21891_4_gram1_run box21891_4_gram1_left_eq box21891_4_gram1_right_eq box21891_4_gram2_checked box21891_4_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
