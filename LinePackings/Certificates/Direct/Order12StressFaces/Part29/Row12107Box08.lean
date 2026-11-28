module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12107Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12107Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12107 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12107_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12107Pattern row12107Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box12107_8_start : Option (Grid 12) := box12107_8_startRows.map Grid.ofRows
private theorem box12107_8_start_eq : (some (angleStart row12107Pattern row12107Cuts (206743370393976, 207112806300908))) = box12107_8_start := by decide +kernel

private def box12107_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_8_start.bind (run row12107Orientation.signs 23 0xb3a7b296a3b7b3a792b6b29621303210a3b7b3a792b6b296439121303210a3b7b3a792b6b29682b561949174b083))).map Grid.toRows)
private def box12107_8_gram0_run0 : Option (Grid 12) := box12107_8_gram0_run0Rows.map Grid.ofRows
private theorem box12107_8_gram0_run0_eq : (box12107_8_start.bind (run row12107Orientation.signs 23 0xb3a7b296a3b7b3a792b6b29621303210a3b7b3a792b6b296439121303210a3b7b3a792b6b29682b561949174b083)) = box12107_8_gram0_run0 := by decide +kernel

private theorem box12107_8_gram0_run : box12107_8_start.bind (run row12107Orientation.signs 23 0xb3a7b296a3b7b3a792b6b29621303210a3b7b3a792b6b296439121303210a3b7b3a792b6b29682b561949174b083) = box12107_8_gram0_run0 :=
  box12107_8_gram0_run0_eq

private def box12107_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_8_gram0_run0 0 0 4 8 (118166467262682) false).map Grid.toRows)
private def box12107_8_gram0_left : Option (Grid 12) := box12107_8_gram0_leftRows.map Grid.ofRows
private theorem box12107_8_gram0_left_eq : splitChild? row12107Orientation.signs box12107_8_gram0_run0 0 0 4 8 (118166467262682) false = box12107_8_gram0_left := by decide +kernel

private def box12107_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_8_gram0_run0 0 0 4 8 (118166467262682) true).map Grid.toRows)
private def box12107_8_gram0_right : Option (Grid 12) := box12107_8_gram0_rightRows.map Grid.ofRows
private theorem box12107_8_gram0_right_eq : splitChild? row12107Orientation.signs box12107_8_gram0_run0 0 0 4 8 (118166467262682) true = box12107_8_gram0_right := by decide +kernel

private def box12107_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_8_gram0_left.bind (run row12107Orientation.signs 8 0xb4807230b08484917081408187418194))).map Grid.toRows)
private def box12107_8_gram1_run0 : Option (Grid 12) := box12107_8_gram1_run0Rows.map Grid.ofRows
private theorem box12107_8_gram1_run0_eq : (box12107_8_gram0_left.bind (run row12107Orientation.signs 8 0xb4807230b08484917081408187418194)) = box12107_8_gram1_run0 := by decide +kernel

private theorem box12107_8_gram1_run : box12107_8_gram0_left.bind (run row12107Orientation.signs 8 0xb4807230b08484917081408187418194) = box12107_8_gram1_run0 :=
  box12107_8_gram1_run0_eq

private def box12107_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_8_gram1_run0 0 0 4 11 (-129055326539447) false).map Grid.toRows)
private def box12107_8_gram1_left : Option (Grid 12) := box12107_8_gram1_leftRows.map Grid.ofRows
private theorem box12107_8_gram1_left_eq : splitChild? row12107Orientation.signs box12107_8_gram1_run0 0 0 4 11 (-129055326539447) false = box12107_8_gram1_left := by decide +kernel

private def box12107_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_8_gram1_run0 0 0 4 11 (-129055326539447) true).map Grid.toRows)
private def box12107_8_gram1_right : Option (Grid 12) := box12107_8_gram1_rightRows.map Grid.ofRows
private theorem box12107_8_gram1_right_eq : splitChild? row12107Orientation.signs box12107_8_gram1_run0 0 0 4 11 (-129055326539447) true = box12107_8_gram1_right := by decide +kernel

private def box12107_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_8_gram1_left.bind (run row12107Orientation.signs 7 0x51989580849190418194917474ba))).map Grid.toRows)
private def box12107_8_gram2_run0 : Option (Grid 12) := box12107_8_gram2_run0Rows.map Grid.ofRows
private theorem box12107_8_gram2_run0_eq : (box12107_8_gram1_left.bind (run row12107Orientation.signs 7 0x51989580849190418194917474ba)) = box12107_8_gram2_run0 := by decide +kernel

private theorem box12107_8_gram2_run : box12107_8_gram1_left.bind (run row12107Orientation.signs 7 0x51989580849190418194917474ba) = box12107_8_gram2_run0 :=
  box12107_8_gram2_run0_eq

private def box12107_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_8_gram2_run0 0 0 4 8 (75940626572501) false).map Grid.toRows)
private def box12107_8_gram2_left : Option (Grid 12) := box12107_8_gram2_leftRows.map Grid.ofRows
private theorem box12107_8_gram2_left_eq : splitChild? row12107Orientation.signs box12107_8_gram2_run0 0 0 4 8 (75940626572501) false = box12107_8_gram2_left := by decide +kernel

private def box12107_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_8_gram2_run0 0 0 4 8 (75940626572501) true).map Grid.toRows)
private def box12107_8_gram2_right : Option (Grid 12) := box12107_8_gram2_rightRows.map Grid.ofRows
private theorem box12107_8_gram2_right_eq : splitChild? row12107Orientation.signs box12107_8_gram2_run0 0 0 4 8 (75940626572501) true = box12107_8_gram2_right := by decide +kernel

private def box12107_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_8_gram2_left.bind (run row12107Orientation.signs 32 0x9210219792b6b296b28572858794978490849174748382b187918491439193814081927187418041b180723021304310321075b821b8b19481947194b1849184708440818741))).map Grid.toRows)
private def box12107_8_gram3_run0 : Option (Grid 12) := box12107_8_gram3_run0Rows.map Grid.ofRows
private theorem box12107_8_gram3_run0_eq : (box12107_8_gram2_left.bind (run row12107Orientation.signs 32 0x9210219792b6b296b28572858794978490849174748382b187918491439193814081927187418041b180723021304310321075b821b8b19481947194b1849184708440818741)) = box12107_8_gram3_run0 := by decide +kernel

private def box12107_8_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_8_gram3_run0.bind (run row12107Orientation.signs 3 0x9210219792b6))).map Grid.toRows)
private def box12107_8_gram3_run32 : Option (Grid 12) := box12107_8_gram3_run32Rows.map Grid.ofRows
private theorem box12107_8_gram3_run32_eq : (box12107_8_gram3_run0.bind (run row12107Orientation.signs 3 0x9210219792b6)) = box12107_8_gram3_run32 := by decide +kernel

private theorem box12107_8_gram3_run : box12107_8_gram2_left.bind (run row12107Orientation.signs 35 0x9210219792b6b296b28572858794978490849174748382b187918491439193814081927187418041b180723021304310321075b821b8b19481947194b1849184708440818741) = box12107_8_gram3_run32 :=
  run_from_eq row12107Orientation.signs 32 3 0x9210219792b6b296b28572858794978490849174748382b187918491439193814081927187418041b180723021304310321075b821b8b19481947194b1849184708440818741 box12107_8_gram3_run0_eq (box12107_8_gram3_run32_eq)

def box12107_8_gram3 : Tree 12 := .close 35 0x9210219792b6b296b28572858794978490849174748382b187918491439193814081927187418041b180723021304310321075b821b8b19481947194b1849184708440818741
private theorem box12107_8_gram3_checked : box12107_8_gram3.checkToFrom row12107Orientation.signs (fun _ => false) box12107_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box12107_8_gram3_run (by decide +kernel)

private theorem box12107_8_gram4_run : box12107_8_gram2_right.bind (run row12107Orientation.signs 0 0x0) = box12107_8_gram2_right :=
  run_from_zero row12107Orientation.signs 0 box12107_8_gram2_right

private def box12107_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_8_gram2_right 0 0 4 11 (-168084066420178) false).map Grid.toRows)
private def box12107_8_gram4_left : Option (Grid 12) := box12107_8_gram4_leftRows.map Grid.ofRows
private theorem box12107_8_gram4_left_eq : splitChild? row12107Orientation.signs box12107_8_gram2_right 0 0 4 11 (-168084066420178) false = box12107_8_gram4_left := by decide +kernel

private def box12107_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_8_gram2_right 0 0 4 11 (-168084066420178) true).map Grid.toRows)
private def box12107_8_gram4_right : Option (Grid 12) := box12107_8_gram4_rightRows.map Grid.ofRows
private theorem box12107_8_gram4_right_eq : splitChild? row12107Orientation.signs box12107_8_gram2_right 0 0 4 11 (-168084066420178) true = box12107_8_gram4_right := by decide +kernel

private def box12107_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_8_gram4_left.bind (run row12107Orientation.signs 4 0x4391917474ba64b9))).map Grid.toRows)
private def box12107_8_gram5_run0 : Option (Grid 12) := box12107_8_gram5_run0Rows.map Grid.ofRows
private theorem box12107_8_gram5_run0_eq : (box12107_8_gram4_left.bind (run row12107Orientation.signs 4 0x4391917474ba64b9)) = box12107_8_gram5_run0 := by decide +kernel

private theorem box12107_8_gram5_run : box12107_8_gram4_left.bind (run row12107Orientation.signs 4 0x4391917474ba64b9) = box12107_8_gram5_run0 :=
  box12107_8_gram5_run0_eq

private def box12107_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_8_gram5_run0 0 0 4 8 (97053546917591) false).map Grid.toRows)
private def box12107_8_gram5_left : Option (Grid 12) := box12107_8_gram5_leftRows.map Grid.ofRows
private theorem box12107_8_gram5_left_eq : splitChild? row12107Orientation.signs box12107_8_gram5_run0 0 0 4 8 (97053546917591) false = box12107_8_gram5_left := by decide +kernel

private def box12107_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_8_gram5_run0 0 0 4 8 (97053546917591) true).map Grid.toRows)
private def box12107_8_gram5_right : Option (Grid 12) := box12107_8_gram5_rightRows.map Grid.ofRows
private theorem box12107_8_gram5_right_eq : splitChild? row12107Orientation.signs box12107_8_gram5_run0 0 0 4 8 (97053546917591) true = box12107_8_gram5_right := by decide +kernel

private def box12107_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_8_gram5_left.bind (run row12107Orientation.signs 30 0x9062603292b132919271934190414031326021606340723061306310431061b961a46384b184708460849381438140818041a1b786948194b1849184))).map Grid.toRows)
private def box12107_8_gram6_run0 : Option (Grid 12) := box12107_8_gram6_run0Rows.map Grid.ofRows
private theorem box12107_8_gram6_run0_eq : (box12107_8_gram5_left.bind (run row12107Orientation.signs 30 0x9062603292b132919271934190414031326021606340723061306310431061b961a46384b184708460849381438140818041a1b786948194b1849184)) = box12107_8_gram6_run0 := by decide +kernel

private theorem box12107_8_gram6_run : box12107_8_gram5_left.bind (run row12107Orientation.signs 30 0x9062603292b132919271934190414031326021606340723061306310431061b961a46384b184708460849381438140818041a1b786948194b1849184) = box12107_8_gram6_run0 :=
  box12107_8_gram6_run0_eq

def box12107_8_gram6 : Tree 12 := .close 30 0x9062603292b132919271934190414031326021606340723061306310431061b961a46384b184708460849381438140818041a1b786948194b1849184
private theorem box12107_8_gram6_checked : box12107_8_gram6.checkToFrom row12107Orientation.signs (fun _ => false) box12107_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box12107_8_gram6_run (by decide +kernel)

private def box12107_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_8_gram5_right.bind (run row12107Orientation.signs 5 0x60844031612043108694))).map Grid.toRows)
private def box12107_8_gram7_run0 : Option (Grid 12) := box12107_8_gram7_run0Rows.map Grid.ofRows
private theorem box12107_8_gram7_run0_eq : (box12107_8_gram5_right.bind (run row12107Orientation.signs 5 0x60844031612043108694)) = box12107_8_gram7_run0 := by decide +kernel

private theorem box12107_8_gram7_run : box12107_8_gram5_right.bind (run row12107Orientation.signs 5 0x60844031612043108694) = box12107_8_gram7_run0 :=
  box12107_8_gram7_run0_eq

private def box12107_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_8_gram7_run0 0 0 4 11 (-187598436360543) false).map Grid.toRows)
private def box12107_8_gram7_left : Option (Grid 12) := box12107_8_gram7_leftRows.map Grid.ofRows
private theorem box12107_8_gram7_left_eq : splitChild? row12107Orientation.signs box12107_8_gram7_run0 0 0 4 11 (-187598436360543) false = box12107_8_gram7_left := by decide +kernel

private def box12107_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_8_gram7_run0 0 0 4 11 (-187598436360543) true).map Grid.toRows)
private def box12107_8_gram7_right : Option (Grid 12) := box12107_8_gram7_rightRows.map Grid.ofRows
private theorem box12107_8_gram7_right_eq : splitChild? row12107Orientation.signs box12107_8_gram7_run0 0 0 4 11 (-187598436360543) true = box12107_8_gram7_right := by decide +kernel

private def box12107_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_8_gram7_left.bind (run row12107Orientation.signs 17 0x61522160612021b965b851b8b1a461a48694a1749174864074ba64b9a197a9b4b894))).map Grid.toRows)
private def box12107_8_gram8_run0 : Option (Grid 12) := box12107_8_gram8_run0Rows.map Grid.ofRows
private theorem box12107_8_gram8_run0_eq : (box12107_8_gram7_left.bind (run row12107Orientation.signs 17 0x61522160612021b965b851b8b1a461a48694a1749174864074ba64b9a197a9b4b894)) = box12107_8_gram8_run0 := by decide +kernel

private theorem box12107_8_gram8_run : box12107_8_gram7_left.bind (run row12107Orientation.signs 17 0x61522160612021b965b851b8b1a461a48694a1749174864074ba64b9a197a9b4b894) = box12107_8_gram8_run0 :=
  box12107_8_gram8_run0_eq

def box12107_8_gram8 : Tree 12 := .close 17 0x61522160612021b965b851b8b1a461a48694a1749174864074ba64b9a197a9b4b894
private theorem box12107_8_gram8_checked : box12107_8_gram8.checkToFrom row12107Orientation.signs (fun _ => false) box12107_8_gram7_left = true :=
  Tree.checkToFrom_close_eq box12107_8_gram8_run (by decide +kernel)

private def box12107_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_8_gram7_right.bind (run row12107Orientation.signs 27 0x803282b1b2919271b261216072306130631097ba61a4a194819463846084b174a1749174a9647064864074ba64b976a9a9b476b4b184))).map Grid.toRows)
private def box12107_8_gram9_run0 : Option (Grid 12) := box12107_8_gram9_run0Rows.map Grid.ofRows
private theorem box12107_8_gram9_run0_eq : (box12107_8_gram7_right.bind (run row12107Orientation.signs 27 0x803282b1b2919271b261216072306130631097ba61a4a194819463846084b174a1749174a9647064864074ba64b976a9a9b476b4b184)) = box12107_8_gram9_run0 := by decide +kernel

private theorem box12107_8_gram9_run : box12107_8_gram7_right.bind (run row12107Orientation.signs 27 0x803282b1b2919271b261216072306130631097ba61a4a194819463846084b174a1749174a9647064864074ba64b976a9a9b476b4b184) = box12107_8_gram9_run0 :=
  box12107_8_gram9_run0_eq

def box12107_8_gram9 : Tree 12 := .close 27 0x803282b1b2919271b261216072306130631097ba61a4a194819463846084b174a1749174a9647064864074ba64b976a9a9b476b4b184
private theorem box12107_8_gram9_checked : box12107_8_gram9.checkToFrom row12107Orientation.signs (fun _ => false) box12107_8_gram7_right = true :=
  Tree.checkToFrom_close_eq box12107_8_gram9_run (by decide +kernel)

def box12107_8_gram7 : Tree 12 := .split 5 0x60844031612043108694 4 11 (-187598436360543) box12107_8_gram8 box12107_8_gram9
private theorem box12107_8_gram7_checked : box12107_8_gram7.checkToFrom row12107Orientation.signs (fun _ => false) box12107_8_gram5_right = true :=
  Tree.checkToFrom_split_eq box12107_8_gram7_run box12107_8_gram7_left_eq box12107_8_gram7_right_eq box12107_8_gram8_checked box12107_8_gram9_checked

def box12107_8_gram5 : Tree 12 := .split 4 0x4391917474ba64b9 4 8 (97053546917591) box12107_8_gram6 box12107_8_gram7
private theorem box12107_8_gram5_checked : box12107_8_gram5.checkToFrom row12107Orientation.signs (fun _ => false) box12107_8_gram4_left = true :=
  Tree.checkToFrom_split_eq box12107_8_gram5_run box12107_8_gram5_left_eq box12107_8_gram5_right_eq box12107_8_gram6_checked box12107_8_gram7_checked

private def box12107_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_8_gram4_right.bind (run row12107Orientation.signs 21 0x6120219772856174607475b182b18741b1802130321051b876b487948194b1849174817474ba64b9b084))).map Grid.toRows)
private def box12107_8_gram10_run0 : Option (Grid 12) := box12107_8_gram10_run0Rows.map Grid.ofRows
private theorem box12107_8_gram10_run0_eq : (box12107_8_gram4_right.bind (run row12107Orientation.signs 21 0x6120219772856174607475b182b18741b1802130321051b876b487948194b1849174817474ba64b9b084)) = box12107_8_gram10_run0 := by decide +kernel

private theorem box12107_8_gram10_run : box12107_8_gram4_right.bind (run row12107Orientation.signs 21 0x6120219772856174607475b182b18741b1802130321051b876b487948194b1849174817474ba64b9b084) = box12107_8_gram10_run0 :=
  box12107_8_gram10_run0_eq

def box12107_8_gram10 : Tree 12 := .close 21 0x6120219772856174607475b182b18741b1802130321051b876b487948194b1849174817474ba64b9b084
private theorem box12107_8_gram10_checked : box12107_8_gram10.checkToFrom row12107Orientation.signs (fun _ => false) box12107_8_gram4_right = true :=
  Tree.checkToFrom_close_eq box12107_8_gram10_run (by decide +kernel)

def box12107_8_gram4 : Tree 12 := .split 0 0x0 4 11 (-168084066420178) box12107_8_gram5 box12107_8_gram10
private theorem box12107_8_gram4_checked : box12107_8_gram4.checkToFrom row12107Orientation.signs (fun _ => false) box12107_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box12107_8_gram4_run box12107_8_gram4_left_eq box12107_8_gram4_right_eq box12107_8_gram5_checked box12107_8_gram10_checked

def box12107_8_gram2 : Tree 12 := .split 7 0x51989580849190418194917474ba 4 8 (75940626572501) box12107_8_gram3 box12107_8_gram4
private theorem box12107_8_gram2_checked : box12107_8_gram2.checkToFrom row12107Orientation.signs (fun _ => false) box12107_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box12107_8_gram2_run box12107_8_gram2_left_eq box12107_8_gram2_right_eq box12107_8_gram3_checked box12107_8_gram4_checked

private def box12107_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_8_gram1_right.bind (run row12107Orientation.signs 21 0x72917261764172b0b23021306120321074ba64b9219792b6b08460846174b480b23084b9619886b4b084))).map Grid.toRows)
private def box12107_8_gram11_run0 : Option (Grid 12) := box12107_8_gram11_run0Rows.map Grid.ofRows
private theorem box12107_8_gram11_run0_eq : (box12107_8_gram1_right.bind (run row12107Orientation.signs 21 0x72917261764172b0b23021306120321074ba64b9219792b6b08460846174b480b23084b9619886b4b084)) = box12107_8_gram11_run0 := by decide +kernel

private theorem box12107_8_gram11_run : box12107_8_gram1_right.bind (run row12107Orientation.signs 21 0x72917261764172b0b23021306120321074ba64b9219792b6b08460846174b480b23084b9619886b4b084) = box12107_8_gram11_run0 :=
  box12107_8_gram11_run0_eq

def box12107_8_gram11 : Tree 12 := .close 21 0x72917261764172b0b23021306120321074ba64b9219792b6b08460846174b480b23084b9619886b4b084
private theorem box12107_8_gram11_checked : box12107_8_gram11.checkToFrom row12107Orientation.signs (fun _ => false) box12107_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box12107_8_gram11_run (by decide +kernel)

def box12107_8_gram1 : Tree 12 := .split 8 0xb4807230b08484917081408187418194 4 11 (-129055326539447) box12107_8_gram2 box12107_8_gram11
private theorem box12107_8_gram1_checked : box12107_8_gram1.checkToFrom row12107Orientation.signs (fun _ => false) box12107_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box12107_8_gram1_run box12107_8_gram1_left_eq box12107_8_gram1_right_eq box12107_8_gram2_checked box12107_8_gram11_checked

private def box12107_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_8_gram0_right.bind (run row12107Orientation.signs 11 0x431040314310403143104031431040314310b4a84031))).map Grid.toRows)
private def box12107_8_gram12_run0 : Option (Grid 12) := box12107_8_gram12_run0Rows.map Grid.ofRows
private theorem box12107_8_gram12_run0_eq : (box12107_8_gram0_right.bind (run row12107Orientation.signs 11 0x431040314310403143104031431040314310b4a84031)) = box12107_8_gram12_run0 := by decide +kernel

private theorem box12107_8_gram12_run : box12107_8_gram0_right.bind (run row12107Orientation.signs 11 0x431040314310403143104031431040314310b4a84031) = box12107_8_gram12_run0 :=
  box12107_8_gram12_run0_eq

private def box12107_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_8_gram12_run0 0 0 4 11 (-143824908483167) false).map Grid.toRows)
private def box12107_8_gram12_left : Option (Grid 12) := box12107_8_gram12_leftRows.map Grid.ofRows
private theorem box12107_8_gram12_left_eq : splitChild? row12107Orientation.signs box12107_8_gram12_run0 0 0 4 11 (-143824908483167) false = box12107_8_gram12_left := by decide +kernel

private def box12107_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_8_gram12_run0 0 0 4 11 (-143824908483167) true).map Grid.toRows)
private def box12107_8_gram12_right : Option (Grid 12) := box12107_8_gram12_rightRows.map Grid.ofRows
private theorem box12107_8_gram12_right_eq : splitChild? row12107Orientation.signs box12107_8_gram12_run0 0 0 4 11 (-143824908483167) true = box12107_8_gram12_right := by decide +kernel

private def box12107_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_8_gram12_left.bind (run row12107Orientation.signs 2 0x74ba64b9))).map Grid.toRows)
private def box12107_8_gram13_run0 : Option (Grid 12) := box12107_8_gram13_run0Rows.map Grid.ofRows
private theorem box12107_8_gram13_run0_eq : (box12107_8_gram12_left.bind (run row12107Orientation.signs 2 0x74ba64b9)) = box12107_8_gram13_run0 := by decide +kernel

private theorem box12107_8_gram13_run : box12107_8_gram12_left.bind (run row12107Orientation.signs 2 0x74ba64b9) = box12107_8_gram13_run0 :=
  box12107_8_gram13_run0_eq

private def box12107_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_8_gram13_run0 0 0 4 8 (162639636781795) false).map Grid.toRows)
private def box12107_8_gram13_left : Option (Grid 12) := box12107_8_gram13_leftRows.map Grid.ofRows
private theorem box12107_8_gram13_left_eq : splitChild? row12107Orientation.signs box12107_8_gram13_run0 0 0 4 8 (162639636781795) false = box12107_8_gram13_left := by decide +kernel

private def box12107_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_8_gram13_run0 0 0 4 8 (162639636781795) true).map Grid.toRows)
private def box12107_8_gram13_right : Option (Grid 12) := box12107_8_gram13_rightRows.map Grid.ofRows
private theorem box12107_8_gram13_right_eq : splitChild? row12107Orientation.signs box12107_8_gram13_run0 0 0 4 8 (162639636781795) true = box12107_8_gram13_right := by decide +kernel

private def box12107_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_8_gram13_left.bind (run row12107Orientation.signs 1 0x4031))).map Grid.toRows)
private def box12107_8_gram14_run0 : Option (Grid 12) := box12107_8_gram14_run0Rows.map Grid.ofRows
private theorem box12107_8_gram14_run0_eq : (box12107_8_gram13_left.bind (run row12107Orientation.signs 1 0x4031)) = box12107_8_gram14_run0 := by decide +kernel

private theorem box12107_8_gram14_run : box12107_8_gram13_left.bind (run row12107Orientation.signs 1 0x4031) = box12107_8_gram14_run0 :=
  box12107_8_gram14_run0_eq

private def box12107_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_8_gram14_run0 0 0 4 11 (-175468857392038) false).map Grid.toRows)
private def box12107_8_gram14_left : Option (Grid 12) := box12107_8_gram14_leftRows.map Grid.ofRows
private theorem box12107_8_gram14_left_eq : splitChild? row12107Orientation.signs box12107_8_gram14_run0 0 0 4 11 (-175468857392038) false = box12107_8_gram14_left := by decide +kernel

private def box12107_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_8_gram14_run0 0 0 4 11 (-175468857392038) true).map Grid.toRows)
private def box12107_8_gram14_right : Option (Grid 12) := box12107_8_gram14_rightRows.map Grid.ofRows
private theorem box12107_8_gram14_right_eq : splitChild? row12107Orientation.signs box12107_8_gram14_run0 0 0 4 11 (-175468857392038) true = box12107_8_gram14_right := by decide +kernel

private def box12107_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_8_gram14_left.bind (run row12107Orientation.signs 11 0x403161a44391a041a19776949174a96474ba64b9a9b4))).map Grid.toRows)
private def box12107_8_gram15_run0 : Option (Grid 12) := box12107_8_gram15_run0Rows.map Grid.ofRows
private theorem box12107_8_gram15_run0_eq : (box12107_8_gram14_left.bind (run row12107Orientation.signs 11 0x403161a44391a041a19776949174a96474ba64b9a9b4)) = box12107_8_gram15_run0 := by decide +kernel

private theorem box12107_8_gram15_run : box12107_8_gram14_left.bind (run row12107Orientation.signs 11 0x403161a44391a041a19776949174a96474ba64b9a9b4) = box12107_8_gram15_run0 :=
  box12107_8_gram15_run0_eq

private def box12107_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_8_gram15_run0 0 0 4 8 (140403052022238) false).map Grid.toRows)
private def box12107_8_gram15_left : Option (Grid 12) := box12107_8_gram15_leftRows.map Grid.ofRows
private theorem box12107_8_gram15_left_eq : splitChild? row12107Orientation.signs box12107_8_gram15_run0 0 0 4 8 (140403052022238) false = box12107_8_gram15_left := by decide +kernel

private def box12107_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_8_gram15_run0 0 0 4 8 (140403052022238) true).map Grid.toRows)
private def box12107_8_gram15_right : Option (Grid 12) := box12107_8_gram15_rightRows.map Grid.ofRows
private theorem box12107_8_gram15_right_eq : splitChild? row12107Orientation.signs box12107_8_gram15_run0 0 0 4 8 (140403052022238) true = box12107_8_gram15_right := by decide +kernel

private def box12107_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_8_gram15_left.bind (run row12107Orientation.signs 17 0x74617641763161306320631063846084403186406120431060a48694a07440314310))).map Grid.toRows)
private def box12107_8_gram16_run0 : Option (Grid 12) := box12107_8_gram16_run0Rows.map Grid.ofRows
private theorem box12107_8_gram16_run0_eq : (box12107_8_gram15_left.bind (run row12107Orientation.signs 17 0x74617641763161306320631063846084403186406120431060a48694a07440314310)) = box12107_8_gram16_run0 := by decide +kernel

private theorem box12107_8_gram16_run : box12107_8_gram15_left.bind (run row12107Orientation.signs 17 0x74617641763161306320631063846084403186406120431060a48694a07440314310) = box12107_8_gram16_run0 :=
  box12107_8_gram16_run0_eq

def box12107_8_gram16 : Tree 12 := .close 17 0x74617641763161306320631063846084403186406120431060a48694a07440314310
private theorem box12107_8_gram16_checked : box12107_8_gram16.checkToFrom row12107Orientation.signs (fun _ => false) box12107_8_gram15_left = true :=
  Tree.checkToFrom_close_eq box12107_8_gram16_run (by decide +kernel)

private def box12107_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_8_gram15_right.bind (run row12107Orientation.signs 2 0xa8646120))).map Grid.toRows)
private def box12107_8_gram17_run0 : Option (Grid 12) := box12107_8_gram17_run0Rows.map Grid.ofRows
private theorem box12107_8_gram17_run0_eq : (box12107_8_gram15_right.bind (run row12107Orientation.signs 2 0xa8646120)) = box12107_8_gram17_run0 := by decide +kernel

private theorem box12107_8_gram17_run : box12107_8_gram15_right.bind (run row12107Orientation.signs 2 0xa8646120) = box12107_8_gram17_run0 :=
  box12107_8_gram17_run0_eq

private def box12107_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_8_gram17_run0 0 0 4 11 (-191290831846473) false).map Grid.toRows)
private def box12107_8_gram17_left : Option (Grid 12) := box12107_8_gram17_leftRows.map Grid.ofRows
private theorem box12107_8_gram17_left_eq : splitChild? row12107Orientation.signs box12107_8_gram17_run0 0 0 4 11 (-191290831846473) false = box12107_8_gram17_left := by decide +kernel

private def box12107_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_8_gram17_run0 0 0 4 11 (-191290831846473) true).map Grid.toRows)
private def box12107_8_gram17_right : Option (Grid 12) := box12107_8_gram17_rightRows.map Grid.ofRows
private theorem box12107_8_gram17_right_eq : splitChild? row12107Orientation.signs box12107_8_gram17_run0 0 0 4 11 (-191290831846473) true = box12107_8_gram17_right := by decide +kernel

private def box12107_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_8_gram17_left.bind (run row12107Orientation.signs 15 0x621021b992b6b286b1a461a486946084a174864074ba64b986a9a9b486b4))).map Grid.toRows)
private def box12107_8_gram18_run0 : Option (Grid 12) := box12107_8_gram18_run0Rows.map Grid.ofRows
private theorem box12107_8_gram18_run0_eq : (box12107_8_gram17_left.bind (run row12107Orientation.signs 15 0x621021b992b6b286b1a461a486946084a174864074ba64b986a9a9b486b4)) = box12107_8_gram18_run0 := by decide +kernel

private theorem box12107_8_gram18_run : box12107_8_gram17_left.bind (run row12107Orientation.signs 15 0x621021b992b6b286b1a461a486946084a174864074ba64b986a9a9b486b4) = box12107_8_gram18_run0 :=
  box12107_8_gram18_run0_eq

def box12107_8_gram18 : Tree 12 := .close 15 0x621021b992b6b286b1a461a486946084a174864074ba64b986a9a9b486b4
private theorem box12107_8_gram18_checked : box12107_8_gram18.checkToFrom row12107Orientation.signs (fun _ => false) box12107_8_gram17_left = true :=
  Tree.checkToFrom_close_eq box12107_8_gram18_run (by decide +kernel)

private def box12107_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_8_gram17_right.bind (run row12107Orientation.signs 21 0x621021b960a892b6b286a6b4b1a461a48694a1749174a074a8647064864074ba64b9a197a9b486b476b4))).map Grid.toRows)
private def box12107_8_gram19_run0 : Option (Grid 12) := box12107_8_gram19_run0Rows.map Grid.ofRows
private theorem box12107_8_gram19_run0_eq : (box12107_8_gram17_right.bind (run row12107Orientation.signs 21 0x621021b960a892b6b286a6b4b1a461a48694a1749174a074a8647064864074ba64b9a197a9b486b476b4)) = box12107_8_gram19_run0 := by decide +kernel

private theorem box12107_8_gram19_run : box12107_8_gram17_right.bind (run row12107Orientation.signs 21 0x621021b960a892b6b286a6b4b1a461a48694a1749174a074a8647064864074ba64b9a197a9b486b476b4) = box12107_8_gram19_run0 :=
  box12107_8_gram19_run0_eq

def box12107_8_gram19 : Tree 12 := .close 21 0x621021b960a892b6b286a6b4b1a461a48694a1749174a074a8647064864074ba64b9a197a9b486b476b4
private theorem box12107_8_gram19_checked : box12107_8_gram19.checkToFrom row12107Orientation.signs (fun _ => false) box12107_8_gram17_right = true :=
  Tree.checkToFrom_close_eq box12107_8_gram19_run (by decide +kernel)

def box12107_8_gram17 : Tree 12 := .split 2 0xa8646120 4 11 (-191290831846473) box12107_8_gram18 box12107_8_gram19
private theorem box12107_8_gram17_checked : box12107_8_gram17.checkToFrom row12107Orientation.signs (fun _ => false) box12107_8_gram15_right = true :=
  Tree.checkToFrom_split_eq box12107_8_gram17_run box12107_8_gram17_left_eq box12107_8_gram17_right_eq box12107_8_gram18_checked box12107_8_gram19_checked

def box12107_8_gram15 : Tree 12 := .split 11 0x403161a44391a041a19776949174a96474ba64b9a9b4 4 8 (140403052022238) box12107_8_gram16 box12107_8_gram17
private theorem box12107_8_gram15_checked : box12107_8_gram15.checkToFrom row12107Orientation.signs (fun _ => false) box12107_8_gram14_left = true :=
  Tree.checkToFrom_split_eq box12107_8_gram15_run box12107_8_gram15_left_eq box12107_8_gram15_right_eq box12107_8_gram16_checked box12107_8_gram17_checked

private def box12107_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_8_gram14_right.bind (run row12107Orientation.signs 32 0x621060b9219792b672b690b6b296b096b0a461746074a064706490629271a04190414031723061209174a07460747064439197ba76b47694a19460849174a96474ba64b9a9b4))).map Grid.toRows)
private def box12107_8_gram20_run0 : Option (Grid 12) := box12107_8_gram20_run0Rows.map Grid.ofRows
private theorem box12107_8_gram20_run0_eq : (box12107_8_gram14_right.bind (run row12107Orientation.signs 32 0x621060b9219792b672b690b6b296b096b0a461746074a064706490629271a04190414031723061209174a07460747064439197ba76b47694a19460849174a96474ba64b9a9b4)) = box12107_8_gram20_run0 := by decide +kernel

private def box12107_8_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_8_gram20_run0.bind (run row12107Orientation.signs 3 0x621060b92197))).map Grid.toRows)
private def box12107_8_gram20_run32 : Option (Grid 12) := box12107_8_gram20_run32Rows.map Grid.ofRows
private theorem box12107_8_gram20_run32_eq : (box12107_8_gram20_run0.bind (run row12107Orientation.signs 3 0x621060b92197)) = box12107_8_gram20_run32 := by decide +kernel

private theorem box12107_8_gram20_run : box12107_8_gram14_right.bind (run row12107Orientation.signs 35 0x621060b9219792b672b690b6b296b096b0a461746074a064706490629271a04190414031723061209174a07460747064439197ba76b47694a19460849174a96474ba64b9a9b4) = box12107_8_gram20_run32 :=
  run_from_eq row12107Orientation.signs 32 3 0x621060b9219792b672b690b6b296b096b0a461746074a064706490629271a04190414031723061209174a07460747064439197ba76b47694a19460849174a96474ba64b9a9b4 box12107_8_gram20_run0_eq (box12107_8_gram20_run32_eq)

def box12107_8_gram20 : Tree 12 := .close 35 0x621060b9219792b672b690b6b296b096b0a461746074a064706490629271a04190414031723061209174a07460747064439197ba76b47694a19460849174a96474ba64b9a9b4
private theorem box12107_8_gram20_checked : box12107_8_gram20.checkToFrom row12107Orientation.signs (fun _ => false) box12107_8_gram14_right = true :=
  Tree.checkToFrom_close_eq box12107_8_gram20_run (by decide +kernel)

def box12107_8_gram14 : Tree 12 := .split 1 0x4031 4 11 (-175468857392038) box12107_8_gram15 box12107_8_gram20
private theorem box12107_8_gram14_checked : box12107_8_gram14.checkToFrom row12107Orientation.signs (fun _ => false) box12107_8_gram13_left = true :=
  Tree.checkToFrom_split_eq box12107_8_gram14_run box12107_8_gram14_left_eq box12107_8_gram14_right_eq box12107_8_gram15_checked box12107_8_gram20_checked

private def box12107_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_8_gram13_right.bind (run row12107Orientation.signs 10 0x725475a8428587ba54a8a86486a48794a8644210))).map Grid.toRows)
private def box12107_8_gram21_run0 : Option (Grid 12) := box12107_8_gram21_run0Rows.map Grid.ofRows
private theorem box12107_8_gram21_run0_eq : (box12107_8_gram13_right.bind (run row12107Orientation.signs 10 0x725475a8428587ba54a8a86486a48794a8644210)) = box12107_8_gram21_run0 := by decide +kernel

private theorem box12107_8_gram21_run : box12107_8_gram13_right.bind (run row12107Orientation.signs 10 0x725475a8428587ba54a8a86486a48794a8644210) = box12107_8_gram21_run0 :=
  box12107_8_gram21_run0_eq

private def box12107_8_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_8_gram21_run0 0 0 4 11 (-175468857392038) false).map Grid.toRows)
private def box12107_8_gram21_left : Option (Grid 12) := box12107_8_gram21_leftRows.map Grid.ofRows
private theorem box12107_8_gram21_left_eq : splitChild? row12107Orientation.signs box12107_8_gram21_run0 0 0 4 11 (-175468857392038) false = box12107_8_gram21_left := by decide +kernel

private def box12107_8_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12107Orientation.signs box12107_8_gram21_run0 0 0 4 11 (-175468857392038) true).map Grid.toRows)
private def box12107_8_gram21_right : Option (Grid 12) := box12107_8_gram21_rightRows.map Grid.ofRows
private theorem box12107_8_gram21_right_eq : splitChild? row12107Orientation.signs box12107_8_gram21_run0 0 0 4 11 (-175468857392038) true = box12107_8_gram21_right := by decide +kernel

private def box12107_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_8_gram21_left.bind (run row12107Orientation.signs 17 0x312021b992b6b296b1a4927121303210a197219772b676949174a96474ba64b9a9b4))).map Grid.toRows)
private def box12107_8_gram22_run0 : Option (Grid 12) := box12107_8_gram22_run0Rows.map Grid.ofRows
private theorem box12107_8_gram22_run0_eq : (box12107_8_gram21_left.bind (run row12107Orientation.signs 17 0x312021b992b6b296b1a4927121303210a197219772b676949174a96474ba64b9a9b4)) = box12107_8_gram22_run0 := by decide +kernel

private theorem box12107_8_gram22_run : box12107_8_gram21_left.bind (run row12107Orientation.signs 17 0x312021b992b6b296b1a4927121303210a197219772b676949174a96474ba64b9a9b4) = box12107_8_gram22_run0 :=
  box12107_8_gram22_run0_eq

def box12107_8_gram22 : Tree 12 := .close 17 0x312021b992b6b296b1a4927121303210a197219772b676949174a96474ba64b9a9b4
private theorem box12107_8_gram22_checked : box12107_8_gram22.checkToFrom row12107Orientation.signs (fun _ => false) box12107_8_gram21_left = true :=
  Tree.checkToFrom_close_eq box12107_8_gram22_run (by decide +kernel)

private def box12107_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_8_gram21_right.bind (run row12107Orientation.signs 15 0x7641612060a8219772b672a5a08576b486a475a491746174a07474ba64b9))).map Grid.toRows)
private def box12107_8_gram23_run0 : Option (Grid 12) := box12107_8_gram23_run0Rows.map Grid.ofRows
private theorem box12107_8_gram23_run0_eq : (box12107_8_gram21_right.bind (run row12107Orientation.signs 15 0x7641612060a8219772b672a5a08576b486a475a491746174a07474ba64b9)) = box12107_8_gram23_run0 := by decide +kernel

private theorem box12107_8_gram23_run : box12107_8_gram21_right.bind (run row12107Orientation.signs 15 0x7641612060a8219772b672a5a08576b486a475a491746174a07474ba64b9) = box12107_8_gram23_run0 :=
  box12107_8_gram23_run0_eq

def box12107_8_gram23 : Tree 12 := .close 15 0x7641612060a8219772b672a5a08576b486a475a491746174a07474ba64b9
private theorem box12107_8_gram23_checked : box12107_8_gram23.checkToFrom row12107Orientation.signs (fun _ => false) box12107_8_gram21_right = true :=
  Tree.checkToFrom_close_eq box12107_8_gram23_run (by decide +kernel)

def box12107_8_gram21 : Tree 12 := .split 10 0x725475a8428587ba54a8a86486a48794a8644210 4 11 (-175468857392038) box12107_8_gram22 box12107_8_gram23
private theorem box12107_8_gram21_checked : box12107_8_gram21.checkToFrom row12107Orientation.signs (fun _ => false) box12107_8_gram13_right = true :=
  Tree.checkToFrom_split_eq box12107_8_gram21_run box12107_8_gram21_left_eq box12107_8_gram21_right_eq box12107_8_gram22_checked box12107_8_gram23_checked

def box12107_8_gram13 : Tree 12 := .split 2 0x74ba64b9 4 8 (162639636781795) box12107_8_gram14 box12107_8_gram21
private theorem box12107_8_gram13_checked : box12107_8_gram13.checkToFrom row12107Orientation.signs (fun _ => false) box12107_8_gram12_left = true :=
  Tree.checkToFrom_split_eq box12107_8_gram13_run box12107_8_gram13_left_eq box12107_8_gram13_right_eq box12107_8_gram14_checked box12107_8_gram21_checked

private def box12107_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12107_8_gram12_right.bind (run row12107Orientation.signs 15 0x923121303210219792b672b69341b2304310b08440314391917484ba74ba))).map Grid.toRows)
private def box12107_8_gram24_run0 : Option (Grid 12) := box12107_8_gram24_run0Rows.map Grid.ofRows
private theorem box12107_8_gram24_run0_eq : (box12107_8_gram12_right.bind (run row12107Orientation.signs 15 0x923121303210219792b672b69341b2304310b08440314391917484ba74ba)) = box12107_8_gram24_run0 := by decide +kernel

private theorem box12107_8_gram24_run : box12107_8_gram12_right.bind (run row12107Orientation.signs 15 0x923121303210219792b672b69341b2304310b08440314391917484ba74ba) = box12107_8_gram24_run0 :=
  box12107_8_gram24_run0_eq

def box12107_8_gram24 : Tree 12 := .close 15 0x923121303210219792b672b69341b2304310b08440314391917484ba74ba
private theorem box12107_8_gram24_checked : box12107_8_gram24.checkToFrom row12107Orientation.signs (fun _ => false) box12107_8_gram12_right = true :=
  Tree.checkToFrom_close_eq box12107_8_gram24_run (by decide +kernel)

def box12107_8_gram12 : Tree 12 := .split 11 0x431040314310403143104031431040314310b4a84031 4 11 (-143824908483167) box12107_8_gram13 box12107_8_gram24
private theorem box12107_8_gram12_checked : box12107_8_gram12.checkToFrom row12107Orientation.signs (fun _ => false) box12107_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box12107_8_gram12_run box12107_8_gram12_left_eq box12107_8_gram12_right_eq box12107_8_gram13_checked box12107_8_gram24_checked

def box12107_8_gram0 : Tree 12 := .split 23 0xb3a7b296a3b7b3a792b6b29621303210a3b7b3a792b6b296439121303210a3b7b3a792b6b29682b561949174b083 4 8 (118166467262682) box12107_8_gram1 box12107_8_gram12
private theorem box12107_8_gram0_checked : box12107_8_gram0.checkToFrom row12107Orientation.signs (fun _ => false) box12107_8_start = true :=
  Tree.checkToFrom_split_eq box12107_8_gram0_run box12107_8_gram0_left_eq box12107_8_gram0_right_eq box12107_8_gram1_checked box12107_8_gram12_checked

def box12107_8 : CoherenceTree 12 := .box box12107_8_gram0

theorem box12107_8_checked : box12107_8.withAngles row12107Pattern row12107Orientation.signs row12107Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12107Pattern) (s := row12107Orientation.signs) (cuts := row12107Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box12107_8_gram0)
    box12107_8_start_eq box12107_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
