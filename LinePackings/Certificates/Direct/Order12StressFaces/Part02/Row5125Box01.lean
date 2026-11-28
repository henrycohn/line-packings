module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5125Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5125Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 5125 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box5125_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row5125Pattern row5125Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box5125_1_start : Option (Grid 12) := box5125_1_startRows.map Grid.ofRows
private theorem box5125_1_start_eq : (some (angleStart row5125Pattern row5125Cuts (204157319045446, 204526754952379))) = box5125_1_start := by decide +kernel

private def box5125_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_1_start.bind (run row5125Orientation.signs 8 0x213032103261217021303210a17451637143))).map Grid.toRows)
private def box5125_1_gram0_run0 : Option (Grid 12) := box5125_1_gram0_run0Rows.map Grid.ofRows
private theorem box5125_1_gram0_run0_eq : (box5125_1_start.bind (run row5125Orientation.signs 8 0x213032103261217021303210a17451637143)) = box5125_1_gram0_run0 := by decide +kernel

private def box5125_1_gram0_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_1_gram0_run0.bind (run row5125Orientation.signs 1 0x2130))).map Grid.toRows)
private def box5125_1_gram0_run8 : Option (Grid 12) := box5125_1_gram0_run8Rows.map Grid.ofRows
private theorem box5125_1_gram0_run8_eq : (box5125_1_gram0_run0.bind (run row5125Orientation.signs 1 0x2130)) = box5125_1_gram0_run8 := by decide +kernel

private theorem box5125_1_gram0_run : box5125_1_start.bind (run row5125Orientation.signs 9 0x213032103261217021303210a17451637143) = box5125_1_gram0_run8 :=
  run_from_eq row5125Orientation.signs 8 1 0x213032103261217021303210a17451637143 box5125_1_gram0_run0_eq (box5125_1_gram0_run8_eq)

private def box5125_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_1_gram0_run8 0 0 6 9 (-109603744591010) false).map Grid.toRows)
private def box5125_1_gram0_left : Option (Grid 12) := box5125_1_gram0_leftRows.map Grid.ofRows
private theorem box5125_1_gram0_left_eq : splitChild? row5125Orientation.signs box5125_1_gram0_run8 0 0 6 9 (-109603744591010) false = box5125_1_gram0_left := by decide +kernel

private def box5125_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_1_gram0_run8 0 0 6 9 (-109603744591010) true).map Grid.toRows)
private def box5125_1_gram0_right : Option (Grid 12) := box5125_1_gram0_rightRows.map Grid.ofRows
private theorem box5125_1_gram0_right_eq : splitChild? row5125Orientation.signs box5125_1_gram0_run8 0 0 6 9 (-109603744591010) true = box5125_1_gram0_right := by decide +kernel

private def box5125_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_1_gram0_left.bind (run row5125Orientation.signs 8 0x713232104371403121303210213032107132437132612130a695326121303210))).map Grid.toRows)
private def box5125_1_gram1_run0 : Option (Grid 12) := box5125_1_gram1_run0Rows.map Grid.ofRows
private theorem box5125_1_gram1_run0_eq : (box5125_1_gram0_left.bind (run row5125Orientation.signs 8 0x713232104371403121303210213032107132437132612130a695326121303210)) = box5125_1_gram1_run0 := by decide +kernel

private def box5125_1_gram1_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_1_gram1_run0.bind (run row5125Orientation.signs 8 0x71323210437140312130321021303210))).map Grid.toRows)
private def box5125_1_gram1_run8 : Option (Grid 12) := box5125_1_gram1_run8Rows.map Grid.ofRows
private theorem box5125_1_gram1_run8_eq : (box5125_1_gram1_run0.bind (run row5125Orientation.signs 8 0x71323210437140312130321021303210)) = box5125_1_gram1_run8 := by decide +kernel

private theorem box5125_1_gram1_run : box5125_1_gram0_left.bind (run row5125Orientation.signs 16 0x713232104371403121303210213032107132437132612130a695326121303210) = box5125_1_gram1_run8 :=
  run_from_eq row5125Orientation.signs 8 8 0x713232104371403121303210213032107132437132612130a695326121303210 box5125_1_gram1_run0_eq (box5125_1_gram1_run8_eq)

private def box5125_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_1_gram1_run8 0 0 10 11 (95805323843554) false).map Grid.toRows)
private def box5125_1_gram1_left : Option (Grid 12) := box5125_1_gram1_leftRows.map Grid.ofRows
private theorem box5125_1_gram1_left_eq : splitChild? row5125Orientation.signs box5125_1_gram1_run8 0 0 10 11 (95805323843554) false = box5125_1_gram1_left := by decide +kernel

private def box5125_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_1_gram1_run8 0 0 10 11 (95805323843554) true).map Grid.toRows)
private def box5125_1_gram1_right : Option (Grid 12) := box5125_1_gram1_rightRows.map Grid.ofRows
private theorem box5125_1_gram1_right_eq : splitChild? row5125Orientation.signs box5125_1_gram1_run8 0 0 10 11 (95805323843554) true = box5125_1_gram1_right := by decide +kernel

private def box5125_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_1_gram1_left.bind (run row5125Orientation.signs 3 0x659776b9b7a5))).map Grid.toRows)
private def box5125_1_gram2_run0 : Option (Grid 12) := box5125_1_gram2_run0Rows.map Grid.ofRows
private theorem box5125_1_gram2_run0_eq : (box5125_1_gram1_left.bind (run row5125Orientation.signs 3 0x659776b9b7a5)) = box5125_1_gram2_run0 := by decide +kernel

private theorem box5125_1_gram2_run : box5125_1_gram1_left.bind (run row5125Orientation.signs 3 0x659776b9b7a5) = box5125_1_gram2_run0 :=
  box5125_1_gram2_run0_eq

private def box5125_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_1_gram2_run0 0 0 6 9 (-157065249771695) false).map Grid.toRows)
private def box5125_1_gram2_left : Option (Grid 12) := box5125_1_gram2_leftRows.map Grid.ofRows
private theorem box5125_1_gram2_left_eq : splitChild? row5125Orientation.signs box5125_1_gram2_run0 0 0 6 9 (-157065249771695) false = box5125_1_gram2_left := by decide +kernel

private def box5125_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_1_gram2_run0 0 0 6 9 (-157065249771695) true).map Grid.toRows)
private def box5125_1_gram2_right : Option (Grid 12) := box5125_1_gram2_rightRows.map Grid.ofRows
private theorem box5125_1_gram2_right_eq : splitChild? row5125Orientation.signs box5125_1_gram2_run0 0 0 6 9 (-157065249771695) true = box5125_1_gram2_right := by decide +kernel

private def box5125_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_1_gram2_left.bind (run row5125Orientation.signs 6 0x76b9b7a9ba97b79676a5a695))).map Grid.toRows)
private def box5125_1_gram3_run0 : Option (Grid 12) := box5125_1_gram3_run0Rows.map Grid.ofRows
private theorem box5125_1_gram3_run0_eq : (box5125_1_gram2_left.bind (run row5125Orientation.signs 6 0x76b9b7a9ba97b79676a5a695)) = box5125_1_gram3_run0 := by decide +kernel

private theorem box5125_1_gram3_run : box5125_1_gram2_left.bind (run row5125Orientation.signs 6 0x76b9b7a9ba97b79676a5a695) = box5125_1_gram3_run0 :=
  box5125_1_gram3_run0_eq

def box5125_1_gram3 : Tree 12 := .close 6 0x76b9b7a9ba97b79676a5a695
private theorem box5125_1_gram3_checked : box5125_1_gram3.checkToFrom row5125Orientation.signs (fun _ => false) box5125_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box5125_1_gram3_run (by decide +kernel)

private def box5125_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_1_gram2_right.bind (run row5125Orientation.signs 1 0xa697))).map Grid.toRows)
private def box5125_1_gram4_run0 : Option (Grid 12) := box5125_1_gram4_run0Rows.map Grid.ofRows
private theorem box5125_1_gram4_run0_eq : (box5125_1_gram2_right.bind (run row5125Orientation.signs 1 0xa697)) = box5125_1_gram4_run0 := by decide +kernel

private theorem box5125_1_gram4_run : box5125_1_gram2_right.bind (run row5125Orientation.signs 1 0xa697) = box5125_1_gram4_run0 :=
  box5125_1_gram4_run0_eq

private def box5125_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_1_gram4_run0 0 0 10 11 (55243029036597) false).map Grid.toRows)
private def box5125_1_gram4_left : Option (Grid 12) := box5125_1_gram4_leftRows.map Grid.ofRows
private theorem box5125_1_gram4_left_eq : splitChild? row5125Orientation.signs box5125_1_gram4_run0 0 0 10 11 (55243029036597) false = box5125_1_gram4_left := by decide +kernel

private def box5125_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_1_gram4_run0 0 0 10 11 (55243029036597) true).map Grid.toRows)
private def box5125_1_gram4_right : Option (Grid 12) := box5125_1_gram4_rightRows.map Grid.ofRows
private theorem box5125_1_gram4_right_eq : splitChild? row5125Orientation.signs box5125_1_gram4_run0 0 0 10 11 (55243029036597) true = box5125_1_gram4_right := by decide +kernel

private def box5125_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_1_gram4_left.bind (run row5125Orientation.signs 1 0xa6b9))).map Grid.toRows)
private def box5125_1_gram5_run0 : Option (Grid 12) := box5125_1_gram5_run0Rows.map Grid.ofRows
private theorem box5125_1_gram5_run0_eq : (box5125_1_gram4_left.bind (run row5125Orientation.signs 1 0xa6b9)) = box5125_1_gram5_run0 := by decide +kernel

private theorem box5125_1_gram5_run : box5125_1_gram4_left.bind (run row5125Orientation.signs 1 0xa6b9) = box5125_1_gram5_run0 :=
  box5125_1_gram5_run0_eq

def box5125_1_gram5 : Tree 12 := .close 1 0xa6b9
private theorem box5125_1_gram5_checked : box5125_1_gram5.checkToFrom row5125Orientation.signs (fun _ => false) box5125_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box5125_1_gram5_run (by decide +kernel)

private def box5125_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_1_gram4_right.bind (run row5125Orientation.signs 8 0x432043b942a9a4b8b4a893a7b4a692a642a6ba96a496b396a3964296a4869376a27692a5a265647396ba86baa6b976b964b9b7a9b4a9))).map Grid.toRows)
private def box5125_1_gram6_run0 : Option (Grid 12) := box5125_1_gram6_run0Rows.map Grid.ofRows
private theorem box5125_1_gram6_run0_eq : (box5125_1_gram4_right.bind (run row5125Orientation.signs 8 0x432043b942a9a4b8b4a893a7b4a692a642a6ba96a496b396a3964296a4869376a27692a5a265647396ba86baa6b976b964b9b7a9b4a9)) = box5125_1_gram6_run0 := by decide +kernel

private def box5125_1_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_1_gram6_run0.bind (run row5125Orientation.signs 8 0x432043b942a9a4b8b4a893a7b4a692a642a6ba96a496b396a3964296a4869376a27692a5a265))).map Grid.toRows)
private def box5125_1_gram6_run8 : Option (Grid 12) := box5125_1_gram6_run8Rows.map Grid.ofRows
private theorem box5125_1_gram6_run8_eq : (box5125_1_gram6_run0.bind (run row5125Orientation.signs 8 0x432043b942a9a4b8b4a893a7b4a692a642a6ba96a496b396a3964296a4869376a27692a5a265)) = box5125_1_gram6_run8 := by decide +kernel

private def box5125_1_gram6_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_1_gram6_run8.bind (run row5125Orientation.signs 8 0x432043b942a9a4b8b4a893a7b4a692a642a6ba96a496))).map Grid.toRows)
private def box5125_1_gram6_run16 : Option (Grid 12) := box5125_1_gram6_run16Rows.map Grid.ofRows
private theorem box5125_1_gram6_run16_eq : (box5125_1_gram6_run8.bind (run row5125Orientation.signs 8 0x432043b942a9a4b8b4a893a7b4a692a642a6ba96a496)) = box5125_1_gram6_run16 := by decide +kernel

private def box5125_1_gram6_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_1_gram6_run16.bind (run row5125Orientation.signs 3 0x432043b942a9))).map Grid.toRows)
private def box5125_1_gram6_run24 : Option (Grid 12) := box5125_1_gram6_run24Rows.map Grid.ofRows
private theorem box5125_1_gram6_run24_eq : (box5125_1_gram6_run16.bind (run row5125Orientation.signs 3 0x432043b942a9)) = box5125_1_gram6_run24 := by decide +kernel

private theorem box5125_1_gram6_run : box5125_1_gram4_right.bind (run row5125Orientation.signs 27 0x432043b942a9a4b8b4a893a7b4a692a642a6ba96a496b396a3964296a4869376a27692a5a265647396ba86baa6b976b964b9b7a9b4a9) = box5125_1_gram6_run24 :=
  run_from_eq row5125Orientation.signs 8 19 0x432043b942a9a4b8b4a893a7b4a692a642a6ba96a496b396a3964296a4869376a27692a5a265647396ba86baa6b976b964b9b7a9b4a9 box5125_1_gram6_run0_eq (run_from_eq row5125Orientation.signs 8 11 0x432043b942a9a4b8b4a893a7b4a692a642a6ba96a496b396a3964296a4869376a27692a5a265 box5125_1_gram6_run8_eq (run_from_eq row5125Orientation.signs 8 3 0x432043b942a9a4b8b4a893a7b4a692a642a6ba96a496 box5125_1_gram6_run16_eq (box5125_1_gram6_run24_eq)))

def box5125_1_gram6 : Tree 12 := .close 27 0x432043b942a9a4b8b4a893a7b4a692a642a6ba96a496b396a3964296a4869376a27692a5a265647396ba86baa6b976b964b9b7a9b4a9
private theorem box5125_1_gram6_checked : box5125_1_gram6.checkToFrom row5125Orientation.signs (fun _ => false) box5125_1_gram4_right = true :=
  Tree.checkToFrom_close_eq box5125_1_gram6_run (by decide +kernel)

def box5125_1_gram4 : Tree 12 := .split 1 0xa697 10 11 (55243029036597) box5125_1_gram5 box5125_1_gram6
private theorem box5125_1_gram4_checked : box5125_1_gram4.checkToFrom row5125Orientation.signs (fun _ => false) box5125_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box5125_1_gram4_run box5125_1_gram4_left_eq box5125_1_gram4_right_eq box5125_1_gram5_checked box5125_1_gram6_checked

def box5125_1_gram2 : Tree 12 := .split 3 0x659776b9b7a5 6 9 (-157065249771695) box5125_1_gram3 box5125_1_gram4
private theorem box5125_1_gram2_checked : box5125_1_gram2.checkToFrom row5125Orientation.signs (fun _ => false) box5125_1_gram1_left = true :=
  Tree.checkToFrom_split_eq box5125_1_gram2_run box5125_1_gram2_left_eq box5125_1_gram2_right_eq box5125_1_gram3_checked box5125_1_gram4_checked

private def box5125_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_1_gram1_right.bind (run row5125Orientation.signs 8 0x742042104295407174a954a9a4b854b7b7a9b4a9b4a8))).map Grid.toRows)
private def box5125_1_gram7_run0 : Option (Grid 12) := box5125_1_gram7_run0Rows.map Grid.ofRows
private theorem box5125_1_gram7_run0_eq : (box5125_1_gram1_right.bind (run row5125Orientation.signs 8 0x742042104295407174a954a9a4b854b7b7a9b4a9b4a8)) = box5125_1_gram7_run0 := by decide +kernel

private def box5125_1_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_1_gram7_run0.bind (run row5125Orientation.signs 3 0x742042104295))).map Grid.toRows)
private def box5125_1_gram7_run8 : Option (Grid 12) := box5125_1_gram7_run8Rows.map Grid.ofRows
private theorem box5125_1_gram7_run8_eq : (box5125_1_gram7_run0.bind (run row5125Orientation.signs 3 0x742042104295)) = box5125_1_gram7_run8 := by decide +kernel

private theorem box5125_1_gram7_run : box5125_1_gram1_right.bind (run row5125Orientation.signs 11 0x742042104295407174a954a9a4b854b7b7a9b4a9b4a8) = box5125_1_gram7_run8 :=
  run_from_eq row5125Orientation.signs 8 3 0x742042104295407174a954a9a4b854b7b7a9b4a9b4a8 box5125_1_gram7_run0_eq (box5125_1_gram7_run8_eq)

def box5125_1_gram7 : Tree 12 := .close 11 0x742042104295407174a954a9a4b854b7b7a9b4a9b4a8
private theorem box5125_1_gram7_checked : box5125_1_gram7.checkToFrom row5125Orientation.signs (fun _ => false) box5125_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box5125_1_gram7_run (by decide +kernel)

def box5125_1_gram1 : Tree 12 := .split 16 0x713232104371403121303210213032107132437132612130a695326121303210 10 11 (95805323843554) box5125_1_gram2 box5125_1_gram7
private theorem box5125_1_gram1_checked : box5125_1_gram1.checkToFrom row5125Orientation.signs (fun _ => false) box5125_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box5125_1_gram1_run box5125_1_gram1_left_eq box5125_1_gram1_right_eq box5125_1_gram2_checked box5125_1_gram7_checked

private def box5125_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_1_gram0_right.bind (run row5125Orientation.signs 8 0xa697762151737132603232102130321032614031213032104371326121303210326121303210))).map Grid.toRows)
private def box5125_1_gram8_run0 : Option (Grid 12) := box5125_1_gram8_run0Rows.map Grid.ofRows
private theorem box5125_1_gram8_run0_eq : (box5125_1_gram0_right.bind (run row5125Orientation.signs 8 0xa697762151737132603232102130321032614031213032104371326121303210326121303210)) = box5125_1_gram8_run0 := by decide +kernel

private def box5125_1_gram8_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_1_gram8_run0.bind (run row5125Orientation.signs 8 0xa6977621517371326032321021303210326140312130))).map Grid.toRows)
private def box5125_1_gram8_run8 : Option (Grid 12) := box5125_1_gram8_run8Rows.map Grid.ofRows
private theorem box5125_1_gram8_run8_eq : (box5125_1_gram8_run0.bind (run row5125Orientation.signs 8 0xa6977621517371326032321021303210326140312130)) = box5125_1_gram8_run8 := by decide +kernel

private def box5125_1_gram8_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_1_gram8_run8.bind (run row5125Orientation.signs 3 0xa69776215173))).map Grid.toRows)
private def box5125_1_gram8_run16 : Option (Grid 12) := box5125_1_gram8_run16Rows.map Grid.ofRows
private theorem box5125_1_gram8_run16_eq : (box5125_1_gram8_run8.bind (run row5125Orientation.signs 3 0xa69776215173)) = box5125_1_gram8_run16 := by decide +kernel

private theorem box5125_1_gram8_run : box5125_1_gram0_right.bind (run row5125Orientation.signs 19 0xa697762151737132603232102130321032614031213032104371326121303210326121303210) = box5125_1_gram8_run16 :=
  run_from_eq row5125Orientation.signs 8 11 0xa697762151737132603232102130321032614031213032104371326121303210326121303210 box5125_1_gram8_run0_eq (run_from_eq row5125Orientation.signs 8 3 0xa6977621517371326032321021303210326140312130 box5125_1_gram8_run8_eq (box5125_1_gram8_run16_eq))

private def box5125_1_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_1_gram8_run16 0 0 10 11 (95805323843554) false).map Grid.toRows)
private def box5125_1_gram8_left : Option (Grid 12) := box5125_1_gram8_leftRows.map Grid.ofRows
private theorem box5125_1_gram8_left_eq : splitChild? row5125Orientation.signs box5125_1_gram8_run16 0 0 10 11 (95805323843554) false = box5125_1_gram8_left := by decide +kernel

private def box5125_1_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_1_gram8_run16 0 0 10 11 (95805323843554) true).map Grid.toRows)
private def box5125_1_gram8_right : Option (Grid 12) := box5125_1_gram8_rightRows.map Grid.ofRows
private theorem box5125_1_gram8_right_eq : splitChild? row5125Orientation.signs box5125_1_gram8_run16 0 0 10 11 (95805323843554) true = box5125_1_gram8_right := by decide +kernel

private def box5125_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_1_gram8_left.bind (run row5125Orientation.signs 1 0xb7a5))).map Grid.toRows)
private def box5125_1_gram9_run0 : Option (Grid 12) := box5125_1_gram9_run0Rows.map Grid.ofRows
private theorem box5125_1_gram9_run0_eq : (box5125_1_gram8_left.bind (run row5125Orientation.signs 1 0xb7a5)) = box5125_1_gram9_run0 := by decide +kernel

private theorem box5125_1_gram9_run : box5125_1_gram8_left.bind (run row5125Orientation.signs 1 0xb7a5) = box5125_1_gram9_run0 :=
  box5125_1_gram9_run0_eq

private def box5125_1_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_1_gram9_run0 0 0 6 9 (-62142239410325) false).map Grid.toRows)
private def box5125_1_gram9_left : Option (Grid 12) := box5125_1_gram9_leftRows.map Grid.ofRows
private theorem box5125_1_gram9_left_eq : splitChild? row5125Orientation.signs box5125_1_gram9_run0 0 0 6 9 (-62142239410325) false = box5125_1_gram9_left := by decide +kernel

private def box5125_1_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_1_gram9_run0 0 0 6 9 (-62142239410325) true).map Grid.toRows)
private def box5125_1_gram9_right : Option (Grid 12) := box5125_1_gram9_rightRows.map Grid.ofRows
private theorem box5125_1_gram9_right_eq : splitChild? row5125Orientation.signs box5125_1_gram9_run0 0 0 6 9 (-62142239410325) true = box5125_1_gram9_right := by decide +kernel

private def box5125_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_1_gram9_left.bind (run row5125Orientation.signs 3 0x65a9a6b9a695))).map Grid.toRows)
private def box5125_1_gram10_run0 : Option (Grid 12) := box5125_1_gram10_run0Rows.map Grid.ofRows
private theorem box5125_1_gram10_run0_eq : (box5125_1_gram9_left.bind (run row5125Orientation.signs 3 0x65a9a6b9a695)) = box5125_1_gram10_run0 := by decide +kernel

private theorem box5125_1_gram10_run : box5125_1_gram9_left.bind (run row5125Orientation.signs 3 0x65a9a6b9a695) = box5125_1_gram10_run0 :=
  box5125_1_gram10_run0_eq

private def box5125_1_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_1_gram10_run0 0 0 10 11 (55243029036597) false).map Grid.toRows)
private def box5125_1_gram10_left : Option (Grid 12) := box5125_1_gram10_leftRows.map Grid.ofRows
private theorem box5125_1_gram10_left_eq : splitChild? row5125Orientation.signs box5125_1_gram10_run0 0 0 10 11 (55243029036597) false = box5125_1_gram10_left := by decide +kernel

private def box5125_1_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_1_gram10_run0 0 0 10 11 (55243029036597) true).map Grid.toRows)
private def box5125_1_gram10_right : Option (Grid 12) := box5125_1_gram10_rightRows.map Grid.ofRows
private theorem box5125_1_gram10_right_eq : splitChild? row5125Orientation.signs box5125_1_gram10_run0 0 0 10 11 (55243029036597) true = box5125_1_gram10_right := by decide +kernel

private def box5125_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_1_gram10_left.bind (run row5125Orientation.signs 8 0x109791b661b5b165b1945194917471646473b17374b964b965a9b48791a6b376a6b976b9b7a9b5a9))).map Grid.toRows)
private def box5125_1_gram11_run0 : Option (Grid 12) := box5125_1_gram11_run0Rows.map Grid.ofRows
private theorem box5125_1_gram11_run0_eq : (box5125_1_gram10_left.bind (run row5125Orientation.signs 8 0x109791b661b5b165b1945194917471646473b17374b964b965a9b48791a6b376a6b976b9b7a9b5a9)) = box5125_1_gram11_run0 := by decide +kernel

private def box5125_1_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_1_gram11_run0.bind (run row5125Orientation.signs 8 0x109791b661b5b165b1945194917471646473b17374b964b9))).map Grid.toRows)
private def box5125_1_gram11_run8 : Option (Grid 12) := box5125_1_gram11_run8Rows.map Grid.ofRows
private theorem box5125_1_gram11_run8_eq : (box5125_1_gram11_run0.bind (run row5125Orientation.signs 8 0x109791b661b5b165b1945194917471646473b17374b964b9)) = box5125_1_gram11_run8 := by decide +kernel

private def box5125_1_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_1_gram11_run8.bind (run row5125Orientation.signs 4 0x109791b661b5b165))).map Grid.toRows)
private def box5125_1_gram11_run16 : Option (Grid 12) := box5125_1_gram11_run16Rows.map Grid.ofRows
private theorem box5125_1_gram11_run16_eq : (box5125_1_gram11_run8.bind (run row5125Orientation.signs 4 0x109791b661b5b165)) = box5125_1_gram11_run16 := by decide +kernel

private theorem box5125_1_gram11_run : box5125_1_gram10_left.bind (run row5125Orientation.signs 20 0x109791b661b5b165b1945194917471646473b17374b964b965a9b48791a6b376a6b976b9b7a9b5a9) = box5125_1_gram11_run16 :=
  run_from_eq row5125Orientation.signs 8 12 0x109791b661b5b165b1945194917471646473b17374b964b965a9b48791a6b376a6b976b9b7a9b5a9 box5125_1_gram11_run0_eq (run_from_eq row5125Orientation.signs 8 4 0x109791b661b5b165b1945194917471646473b17374b964b9 box5125_1_gram11_run8_eq (box5125_1_gram11_run16_eq))

def box5125_1_gram11 : Tree 12 := .close 20 0x109791b661b5b165b1945194917471646473b17374b964b965a9b48791a6b376a6b976b9b7a9b5a9
private theorem box5125_1_gram11_checked : box5125_1_gram11.checkToFrom row5125Orientation.signs (fun _ => false) box5125_1_gram10_left = true :=
  Tree.checkToFrom_close_eq box5125_1_gram11_run (by decide +kernel)

private def box5125_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_1_gram10_right.bind (run row5125Orientation.signs 8 0xb372b352b261b3212130b39632b5b172b261b1a993a7a396a196b365b194918493a7b396a3969875816593b791a687b5a6b586b5b26585bab7a9b5a9b4a9))).map Grid.toRows)
private def box5125_1_gram12_run0 : Option (Grid 12) := box5125_1_gram12_run0Rows.map Grid.ofRows
private theorem box5125_1_gram12_run0_eq : (box5125_1_gram10_right.bind (run row5125Orientation.signs 8 0xb372b352b261b3212130b39632b5b172b261b1a993a7a396a196b365b194918493a7b396a3969875816593b791a687b5a6b586b5b26585bab7a9b5a9b4a9)) = box5125_1_gram12_run0 := by decide +kernel

private def box5125_1_gram12_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_1_gram12_run0.bind (run row5125Orientation.signs 8 0xb372b352b261b3212130b39632b5b172b261b1a993a7a396a196b365b194918493a7b396a3969875816593b791a6))).map Grid.toRows)
private def box5125_1_gram12_run8 : Option (Grid 12) := box5125_1_gram12_run8Rows.map Grid.ofRows
private theorem box5125_1_gram12_run8_eq : (box5125_1_gram12_run0.bind (run row5125Orientation.signs 8 0xb372b352b261b3212130b39632b5b172b261b1a993a7a396a196b365b194918493a7b396a3969875816593b791a6)) = box5125_1_gram12_run8 := by decide +kernel

private def box5125_1_gram12_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_1_gram12_run8.bind (run row5125Orientation.signs 8 0xb372b352b261b3212130b39632b5b172b261b1a993a7a396a196b365b194))).map Grid.toRows)
private def box5125_1_gram12_run16 : Option (Grid 12) := box5125_1_gram12_run16Rows.map Grid.ofRows
private theorem box5125_1_gram12_run16_eq : (box5125_1_gram12_run8.bind (run row5125Orientation.signs 8 0xb372b352b261b3212130b39632b5b172b261b1a993a7a396a196b365b194)) = box5125_1_gram12_run16 := by decide +kernel

private def box5125_1_gram12_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_1_gram12_run16.bind (run row5125Orientation.signs 7 0xb372b352b261b3212130b39632b5))).map Grid.toRows)
private def box5125_1_gram12_run24 : Option (Grid 12) := box5125_1_gram12_run24Rows.map Grid.ofRows
private theorem box5125_1_gram12_run24_eq : (box5125_1_gram12_run16.bind (run row5125Orientation.signs 7 0xb372b352b261b3212130b39632b5)) = box5125_1_gram12_run24 := by decide +kernel

private theorem box5125_1_gram12_run : box5125_1_gram10_right.bind (run row5125Orientation.signs 31 0xb372b352b261b3212130b39632b5b172b261b1a993a7a396a196b365b194918493a7b396a3969875816593b791a687b5a6b586b5b26585bab7a9b5a9b4a9) = box5125_1_gram12_run24 :=
  run_from_eq row5125Orientation.signs 8 23 0xb372b352b261b3212130b39632b5b172b261b1a993a7a396a196b365b194918493a7b396a3969875816593b791a687b5a6b586b5b26585bab7a9b5a9b4a9 box5125_1_gram12_run0_eq (run_from_eq row5125Orientation.signs 8 15 0xb372b352b261b3212130b39632b5b172b261b1a993a7a396a196b365b194918493a7b396a3969875816593b791a6 box5125_1_gram12_run8_eq (run_from_eq row5125Orientation.signs 8 7 0xb372b352b261b3212130b39632b5b172b261b1a993a7a396a196b365b194 box5125_1_gram12_run16_eq (box5125_1_gram12_run24_eq)))

def box5125_1_gram12 : Tree 12 := .close 31 0xb372b352b261b3212130b39632b5b172b261b1a993a7a396a196b365b194918493a7b396a3969875816593b791a687b5a6b586b5b26585bab7a9b5a9b4a9
private theorem box5125_1_gram12_checked : box5125_1_gram12.checkToFrom row5125Orientation.signs (fun _ => false) box5125_1_gram10_right = true :=
  Tree.checkToFrom_close_eq box5125_1_gram12_run (by decide +kernel)

def box5125_1_gram10 : Tree 12 := .split 3 0x65a9a6b9a695 10 11 (55243029036597) box5125_1_gram11 box5125_1_gram12
private theorem box5125_1_gram10_checked : box5125_1_gram10.checkToFrom row5125Orientation.signs (fun _ => false) box5125_1_gram9_left = true :=
  Tree.checkToFrom_split_eq box5125_1_gram10_run box5125_1_gram10_left_eq box5125_1_gram10_right_eq box5125_1_gram11_checked box5125_1_gram12_checked

private def box5125_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_1_gram9_right.bind (run row5125Orientation.signs 8 0xa29742959261b1a991a6a196a6b9a697b3969163))).map Grid.toRows)
private def box5125_1_gram13_run0 : Option (Grid 12) := box5125_1_gram13_run0Rows.map Grid.ofRows
private theorem box5125_1_gram13_run0_eq : (box5125_1_gram9_right.bind (run row5125Orientation.signs 8 0xa29742959261b1a991a6a196a6b9a697b3969163)) = box5125_1_gram13_run0 := by decide +kernel

private def box5125_1_gram13_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_1_gram13_run0.bind (run row5125Orientation.signs 2 0xa2974295))).map Grid.toRows)
private def box5125_1_gram13_run8 : Option (Grid 12) := box5125_1_gram13_run8Rows.map Grid.ofRows
private theorem box5125_1_gram13_run8_eq : (box5125_1_gram13_run0.bind (run row5125Orientation.signs 2 0xa2974295)) = box5125_1_gram13_run8 := by decide +kernel

private theorem box5125_1_gram13_run : box5125_1_gram9_right.bind (run row5125Orientation.signs 10 0xa29742959261b1a991a6a196a6b9a697b3969163) = box5125_1_gram13_run8 :=
  run_from_eq row5125Orientation.signs 8 2 0xa29742959261b1a991a6a196a6b9a697b3969163 box5125_1_gram13_run0_eq (box5125_1_gram13_run8_eq)

private def box5125_1_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_1_gram13_run8 0 0 10 11 (55243029036597) false).map Grid.toRows)
private def box5125_1_gram13_left : Option (Grid 12) := box5125_1_gram13_leftRows.map Grid.ofRows
private theorem box5125_1_gram13_left_eq : splitChild? row5125Orientation.signs box5125_1_gram13_run8 0 0 10 11 (55243029036597) false = box5125_1_gram13_left := by decide +kernel

private def box5125_1_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5125Orientation.signs box5125_1_gram13_run8 0 0 10 11 (55243029036597) true).map Grid.toRows)
private def box5125_1_gram13_right : Option (Grid 12) := box5125_1_gram13_rightRows.map Grid.ofRows
private theorem box5125_1_gram13_right_eq : splitChild? row5125Orientation.signs box5125_1_gram13_run8 0 0 10 11 (55243029036597) true = box5125_1_gram13_right := by decide +kernel

private def box5125_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_1_gram13_left.bind (run row5125Orientation.signs 8 0x74212130321021ba74b9a2b842b8b2a8a2b582b5b18482743274a1b2b472b172b261432142704287b2a5a295b1849274827481728271824140314321427042108174407174b9b48787ba85bab7a9b5a9))).map Grid.toRows)
private def box5125_1_gram14_run0 : Option (Grid 12) := box5125_1_gram14_run0Rows.map Grid.ofRows
private theorem box5125_1_gram14_run0_eq : (box5125_1_gram13_left.bind (run row5125Orientation.signs 8 0x74212130321021ba74b9a2b842b8b2a8a2b582b5b18482743274a1b2b472b172b261432142704287b2a5a295b1849274827481728271824140314321427042108174407174b9b48787ba85bab7a9b5a9)) = box5125_1_gram14_run0 := by decide +kernel

private def box5125_1_gram14_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_1_gram14_run0.bind (run row5125Orientation.signs 8 0x74212130321021ba74b9a2b842b8b2a8a2b582b5b18482743274a1b2b472b172b261432142704287b2a5a295b184927482748172827182414031432142704210))).map Grid.toRows)
private def box5125_1_gram14_run8 : Option (Grid 12) := box5125_1_gram14_run8Rows.map Grid.ofRows
private theorem box5125_1_gram14_run8_eq : (box5125_1_gram14_run0.bind (run row5125Orientation.signs 8 0x74212130321021ba74b9a2b842b8b2a8a2b582b5b18482743274a1b2b472b172b261432142704287b2a5a295b184927482748172827182414031432142704210)) = box5125_1_gram14_run8 := by decide +kernel

private def box5125_1_gram14_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_1_gram14_run8.bind (run row5125Orientation.signs 8 0x74212130321021ba74b9a2b842b8b2a8a2b582b5b18482743274a1b2b472b172b261432142704287b2a5a295b1849274))).map Grid.toRows)
private def box5125_1_gram14_run16 : Option (Grid 12) := box5125_1_gram14_run16Rows.map Grid.ofRows
private theorem box5125_1_gram14_run16_eq : (box5125_1_gram14_run8.bind (run row5125Orientation.signs 8 0x74212130321021ba74b9a2b842b8b2a8a2b582b5b18482743274a1b2b472b172b261432142704287b2a5a295b1849274)) = box5125_1_gram14_run16 := by decide +kernel

private def box5125_1_gram14_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_1_gram14_run16.bind (run row5125Orientation.signs 8 0x74212130321021ba74b9a2b842b8b2a8a2b582b5b18482743274a1b2b472b172))).map Grid.toRows)
private def box5125_1_gram14_run24 : Option (Grid 12) := box5125_1_gram14_run24Rows.map Grid.ofRows
private theorem box5125_1_gram14_run24_eq : (box5125_1_gram14_run16.bind (run row5125Orientation.signs 8 0x74212130321021ba74b9a2b842b8b2a8a2b582b5b18482743274a1b2b472b172)) = box5125_1_gram14_run24 := by decide +kernel

private def box5125_1_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_1_gram14_run24.bind (run row5125Orientation.signs 8 0x74212130321021ba74b9a2b842b8b2a8))).map Grid.toRows)
private def box5125_1_gram14_run32 : Option (Grid 12) := box5125_1_gram14_run32Rows.map Grid.ofRows
private theorem box5125_1_gram14_run32_eq : (box5125_1_gram14_run24.bind (run row5125Orientation.signs 8 0x74212130321021ba74b9a2b842b8b2a8)) = box5125_1_gram14_run32 := by decide +kernel

private theorem box5125_1_gram14_run : box5125_1_gram13_left.bind (run row5125Orientation.signs 40 0x74212130321021ba74b9a2b842b8b2a8a2b582b5b18482743274a1b2b472b172b261432142704287b2a5a295b1849274827481728271824140314321427042108174407174b9b48787ba85bab7a9b5a9) = box5125_1_gram14_run32 :=
  run_from_eq row5125Orientation.signs 8 32 0x74212130321021ba74b9a2b842b8b2a8a2b582b5b18482743274a1b2b472b172b261432142704287b2a5a295b1849274827481728271824140314321427042108174407174b9b48787ba85bab7a9b5a9 box5125_1_gram14_run0_eq (run_from_eq row5125Orientation.signs 8 24 0x74212130321021ba74b9a2b842b8b2a8a2b582b5b18482743274a1b2b472b172b261432142704287b2a5a295b184927482748172827182414031432142704210 box5125_1_gram14_run8_eq (run_from_eq row5125Orientation.signs 8 16 0x74212130321021ba74b9a2b842b8b2a8a2b582b5b18482743274a1b2b472b172b261432142704287b2a5a295b1849274 box5125_1_gram14_run16_eq (run_from_eq row5125Orientation.signs 8 8 0x74212130321021ba74b9a2b842b8b2a8a2b582b5b18482743274a1b2b472b172 box5125_1_gram14_run24_eq (box5125_1_gram14_run32_eq))))

def box5125_1_gram14 : Tree 12 := .close 40 0x74212130321021ba74b9a2b842b8b2a8a2b582b5b18482743274a1b2b472b172b261432142704287b2a5a295b1849274827481728271824140314321427042108174407174b9b48787ba85bab7a9b5a9
private theorem box5125_1_gram14_checked : box5125_1_gram14.checkToFrom row5125Orientation.signs (fun _ => false) box5125_1_gram13_left = true :=
  Tree.checkToFrom_close_eq box5125_1_gram14_run (by decide +kernel)

private def box5125_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_1_gram13_right.bind (run row5125Orientation.signs 8 0x531051a7508771b651b6a19651968065b19491848172806250628271804140316521b470512065a9a69786b582b59875b075b2658165b0637063b253506243717621652165a951a7b37687b57163516386ba85baa6b976b965b9b7a9b5a9))).map Grid.toRows)
private def box5125_1_gram15_run0 : Option (Grid 12) := box5125_1_gram15_run0Rows.map Grid.ofRows
private theorem box5125_1_gram15_run0_eq : (box5125_1_gram13_right.bind (run row5125Orientation.signs 8 0x531051a7508771b651b6a19651968065b19491848172806250628271804140316521b470512065a9a69786b582b59875b075b2658165b0637063b253506243717621652165a951a7b37687b57163516386ba85baa6b976b965b9b7a9b5a9)) = box5125_1_gram15_run0 := by decide +kernel

private def box5125_1_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_1_gram15_run0.bind (run row5125Orientation.signs 8 0x531051a7508771b651b6a19651968065b19491848172806250628271804140316521b470512065a9a69786b582b59875b075b2658165b0637063b253506243717621652165a951a7b37687b57163))).map Grid.toRows)
private def box5125_1_gram15_run8 : Option (Grid 12) := box5125_1_gram15_run8Rows.map Grid.ofRows
private theorem box5125_1_gram15_run8_eq : (box5125_1_gram15_run0.bind (run row5125Orientation.signs 8 0x531051a7508771b651b6a19651968065b19491848172806250628271804140316521b470512065a9a69786b582b59875b075b2658165b0637063b253506243717621652165a951a7b37687b57163)) = box5125_1_gram15_run8 := by decide +kernel

private def box5125_1_gram15_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_1_gram15_run8.bind (run row5125Orientation.signs 8 0x531051a7508771b651b6a19651968065b19491848172806250628271804140316521b470512065a9a69786b582b59875b075b2658165b0637063b2535062))).map Grid.toRows)
private def box5125_1_gram15_run16 : Option (Grid 12) := box5125_1_gram15_run16Rows.map Grid.ofRows
private theorem box5125_1_gram15_run16_eq : (box5125_1_gram15_run8.bind (run row5125Orientation.signs 8 0x531051a7508771b651b6a19651968065b19491848172806250628271804140316521b470512065a9a69786b582b59875b075b2658165b0637063b2535062)) = box5125_1_gram15_run16 := by decide +kernel

private def box5125_1_gram15_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_1_gram15_run16.bind (run row5125Orientation.signs 8 0x531051a7508771b651b6a19651968065b19491848172806250628271804140316521b470512065a9a69786b582b5))).map Grid.toRows)
private def box5125_1_gram15_run24 : Option (Grid 12) := box5125_1_gram15_run24Rows.map Grid.ofRows
private theorem box5125_1_gram15_run24_eq : (box5125_1_gram15_run16.bind (run row5125Orientation.signs 8 0x531051a7508771b651b6a19651968065b19491848172806250628271804140316521b470512065a9a69786b582b5)) = box5125_1_gram15_run24 := by decide +kernel

private def box5125_1_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_1_gram15_run24.bind (run row5125Orientation.signs 8 0x531051a7508771b651b6a19651968065b194918481728062506282718041))).map Grid.toRows)
private def box5125_1_gram15_run32 : Option (Grid 12) := box5125_1_gram15_run32Rows.map Grid.ofRows
private theorem box5125_1_gram15_run32_eq : (box5125_1_gram15_run24.bind (run row5125Orientation.signs 8 0x531051a7508771b651b6a19651968065b194918481728062506282718041)) = box5125_1_gram15_run32 := by decide +kernel

private def box5125_1_gram15_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_1_gram15_run32.bind (run row5125Orientation.signs 7 0x531051a7508771b651b6a1965196))).map Grid.toRows)
private def box5125_1_gram15_run40 : Option (Grid 12) := box5125_1_gram15_run40Rows.map Grid.ofRows
private theorem box5125_1_gram15_run40_eq : (box5125_1_gram15_run32.bind (run row5125Orientation.signs 7 0x531051a7508771b651b6a1965196)) = box5125_1_gram15_run40 := by decide +kernel

private theorem box5125_1_gram15_run : box5125_1_gram13_right.bind (run row5125Orientation.signs 47 0x531051a7508771b651b6a19651968065b19491848172806250628271804140316521b470512065a9a69786b582b59875b075b2658165b0637063b253506243717621652165a951a7b37687b57163516386ba85baa6b976b965b9b7a9b5a9) = box5125_1_gram15_run40 :=
  run_from_eq row5125Orientation.signs 8 39 0x531051a7508771b651b6a19651968065b19491848172806250628271804140316521b470512065a9a69786b582b59875b075b2658165b0637063b253506243717621652165a951a7b37687b57163516386ba85baa6b976b965b9b7a9b5a9 box5125_1_gram15_run0_eq (run_from_eq row5125Orientation.signs 8 31 0x531051a7508771b651b6a19651968065b19491848172806250628271804140316521b470512065a9a69786b582b59875b075b2658165b0637063b253506243717621652165a951a7b37687b57163 box5125_1_gram15_run8_eq (run_from_eq row5125Orientation.signs 8 23 0x531051a7508771b651b6a19651968065b19491848172806250628271804140316521b470512065a9a69786b582b59875b075b2658165b0637063b2535062 box5125_1_gram15_run16_eq (run_from_eq row5125Orientation.signs 8 15 0x531051a7508771b651b6a19651968065b19491848172806250628271804140316521b470512065a9a69786b582b5 box5125_1_gram15_run24_eq (run_from_eq row5125Orientation.signs 8 7 0x531051a7508771b651b6a19651968065b194918481728062506282718041 box5125_1_gram15_run32_eq (box5125_1_gram15_run40_eq)))))

def box5125_1_gram15 : Tree 12 := .close 47 0x531051a7508771b651b6a19651968065b19491848172806250628271804140316521b470512065a9a69786b582b59875b075b2658165b0637063b253506243717621652165a951a7b37687b57163516386ba85baa6b976b965b9b7a9b5a9
private theorem box5125_1_gram15_checked : box5125_1_gram15.checkToFrom row5125Orientation.signs (fun _ => false) box5125_1_gram13_right = true :=
  Tree.checkToFrom_close_eq box5125_1_gram15_run (by decide +kernel)

def box5125_1_gram13 : Tree 12 := .split 10 0xa29742959261b1a991a6a196a6b9a697b3969163 10 11 (55243029036597) box5125_1_gram14 box5125_1_gram15
private theorem box5125_1_gram13_checked : box5125_1_gram13.checkToFrom row5125Orientation.signs (fun _ => false) box5125_1_gram9_right = true :=
  Tree.checkToFrom_split_eq box5125_1_gram13_run box5125_1_gram13_left_eq box5125_1_gram13_right_eq box5125_1_gram14_checked box5125_1_gram15_checked

def box5125_1_gram9 : Tree 12 := .split 1 0xb7a5 6 9 (-62142239410325) box5125_1_gram10 box5125_1_gram13
private theorem box5125_1_gram9_checked : box5125_1_gram9.checkToFrom row5125Orientation.signs (fun _ => false) box5125_1_gram8_left = true :=
  Tree.checkToFrom_split_eq box5125_1_gram9_run box5125_1_gram9_left_eq box5125_1_gram9_right_eq box5125_1_gram10_checked box5125_1_gram13_checked

private def box5125_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_1_gram8_right.bind (run row5125Orientation.signs 8 0x742042104295407174a954a9a4b854b7b7a9b4a9b4a8))).map Grid.toRows)
private def box5125_1_gram16_run0 : Option (Grid 12) := box5125_1_gram16_run0Rows.map Grid.ofRows
private theorem box5125_1_gram16_run0_eq : (box5125_1_gram8_right.bind (run row5125Orientation.signs 8 0x742042104295407174a954a9a4b854b7b7a9b4a9b4a8)) = box5125_1_gram16_run0 := by decide +kernel

private def box5125_1_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5125_1_gram16_run0.bind (run row5125Orientation.signs 3 0x742042104295))).map Grid.toRows)
private def box5125_1_gram16_run8 : Option (Grid 12) := box5125_1_gram16_run8Rows.map Grid.ofRows
private theorem box5125_1_gram16_run8_eq : (box5125_1_gram16_run0.bind (run row5125Orientation.signs 3 0x742042104295)) = box5125_1_gram16_run8 := by decide +kernel

private theorem box5125_1_gram16_run : box5125_1_gram8_right.bind (run row5125Orientation.signs 11 0x742042104295407174a954a9a4b854b7b7a9b4a9b4a8) = box5125_1_gram16_run8 :=
  run_from_eq row5125Orientation.signs 8 3 0x742042104295407174a954a9a4b854b7b7a9b4a9b4a8 box5125_1_gram16_run0_eq (box5125_1_gram16_run8_eq)

def box5125_1_gram16 : Tree 12 := .close 11 0x742042104295407174a954a9a4b854b7b7a9b4a9b4a8
private theorem box5125_1_gram16_checked : box5125_1_gram16.checkToFrom row5125Orientation.signs (fun _ => false) box5125_1_gram8_right = true :=
  Tree.checkToFrom_close_eq box5125_1_gram16_run (by decide +kernel)

def box5125_1_gram8 : Tree 12 := .split 19 0xa697762151737132603232102130321032614031213032104371326121303210326121303210 10 11 (95805323843554) box5125_1_gram9 box5125_1_gram16
private theorem box5125_1_gram8_checked : box5125_1_gram8.checkToFrom row5125Orientation.signs (fun _ => false) box5125_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box5125_1_gram8_run box5125_1_gram8_left_eq box5125_1_gram8_right_eq box5125_1_gram9_checked box5125_1_gram16_checked

def box5125_1_gram0 : Tree 12 := .split 9 0x213032103261217021303210a17451637143 6 9 (-109603744591010) box5125_1_gram1 box5125_1_gram8
private theorem box5125_1_gram0_checked : box5125_1_gram0.checkToFrom row5125Orientation.signs (fun _ => false) box5125_1_start = true :=
  Tree.checkToFrom_split_eq box5125_1_gram0_run box5125_1_gram0_left_eq box5125_1_gram0_right_eq box5125_1_gram1_checked box5125_1_gram8_checked

def box5125_1 : CoherenceTree 12 := .box box5125_1_gram0

theorem box5125_1_checked : box5125_1.withAngles row5125Pattern row5125Orientation.signs row5125Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row5125Pattern) (s := row5125Orientation.signs) (cuts := row5125Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box5125_1_gram0)
    box5125_1_start_eq box5125_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
