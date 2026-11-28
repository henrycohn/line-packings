module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part69.Row19567Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part69.Row19567Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 19567 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box19567_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row19567Pattern row19567Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box19567_1_start : Option (Grid 12) := box19567_1_startRows.map Grid.ofRows
private theorem box19567_1_start_eq : (some (angleStart row19567Pattern row19567Cuts (204157319045446, 204526754952379))) = box19567_1_start := by decide +kernel

private def box19567_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_1_start.bind (run row19567Orientation.signs 10 0x21533210215321303210a1742153635121303210))).map Grid.toRows)
private def box19567_1_gram0_run0 : Option (Grid 12) := box19567_1_gram0_run0Rows.map Grid.ofRows
private theorem box19567_1_gram0_run0_eq : (box19567_1_start.bind (run row19567Orientation.signs 10 0x21533210215321303210a1742153635121303210)) = box19567_1_gram0_run0 := by decide +kernel

private theorem box19567_1_gram0_run : box19567_1_start.bind (run row19567Orientation.signs 10 0x21533210215321303210a1742153635121303210) = box19567_1_gram0_run0 :=
  box19567_1_gram0_run0_eq

private def box19567_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_1_gram0_run0 0 0 3 9 (109603744591009) false).map Grid.toRows)
private def box19567_1_gram0_left : Option (Grid 12) := box19567_1_gram0_leftRows.map Grid.ofRows
private theorem box19567_1_gram0_left_eq : splitChild? row19567Orientation.signs box19567_1_gram0_run0 0 0 3 9 (109603744591009) false = box19567_1_gram0_left := by decide +kernel

private def box19567_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_1_gram0_run0 0 0 3 9 (109603744591009) true).map Grid.toRows)
private def box19567_1_gram0_right : Option (Grid 12) := box19567_1_gram0_rightRows.map Grid.ofRows
private theorem box19567_1_gram0_right_eq : splitChild? row19567Orientation.signs box19567_1_gram0_run0 0 0 3 9 (109603744591009) true = box19567_1_gram0_right := by decide +kernel

private def box19567_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_1_gram0_left.bind (run row19567Orientation.signs 7 0x639443212130a2949243321043a9))).map Grid.toRows)
private def box19567_1_gram1_run0 : Option (Grid 12) := box19567_1_gram1_run0Rows.map Grid.ofRows
private theorem box19567_1_gram1_run0_eq : (box19567_1_gram0_left.bind (run row19567Orientation.signs 7 0x639443212130a2949243321043a9)) = box19567_1_gram1_run0 := by decide +kernel

private theorem box19567_1_gram1_run : box19567_1_gram0_left.bind (run row19567Orientation.signs 7 0x639443212130a2949243321043a9) = box19567_1_gram1_run0 :=
  box19567_1_gram1_run0_eq

private def box19567_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_1_gram1_run0 0 0 3 4 (71802982173810) false).map Grid.toRows)
private def box19567_1_gram1_left : Option (Grid 12) := box19567_1_gram1_leftRows.map Grid.ofRows
private theorem box19567_1_gram1_left_eq : splitChild? row19567Orientation.signs box19567_1_gram1_run0 0 0 3 4 (71802982173810) false = box19567_1_gram1_left := by decide +kernel

private def box19567_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_1_gram1_run0 0 0 3 4 (71802982173810) true).map Grid.toRows)
private def box19567_1_gram1_right : Option (Grid 12) := box19567_1_gram1_rightRows.map Grid.ofRows
private theorem box19567_1_gram1_right_eq : splitChild? row19567Orientation.signs box19567_1_gram1_run0 0 0 3 4 (71802982173810) true = box19567_1_gram1_right := by decide +kernel

private def box19567_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_1_gram1_left.bind (run row19567Orientation.signs 12 0x605260516531502121303210615321535362639465323240))).map Grid.toRows)
private def box19567_1_gram2_run0 : Option (Grid 12) := box19567_1_gram2_run0Rows.map Grid.ofRows
private theorem box19567_1_gram2_run0_eq : (box19567_1_gram1_left.bind (run row19567Orientation.signs 12 0x605260516531502121303210615321535362639465323240)) = box19567_1_gram2_run0 := by decide +kernel

private theorem box19567_1_gram2_run : box19567_1_gram1_left.bind (run row19567Orientation.signs 12 0x605260516531502121303210615321535362639465323240) = box19567_1_gram2_run0 :=
  box19567_1_gram2_run0_eq

def box19567_1_gram2 : Tree 12 := .close 12 0x605260516531502121303210615321535362639465323240
private theorem box19567_1_gram2_checked : box19567_1_gram2.checkToFrom row19567Orientation.signs (fun _ => false) box19567_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box19567_1_gram2_run (by decide +kernel)

private def box19567_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_1_gram1_right.bind (run row19567Orientation.signs 5 0x312032a9a296a3949243))).map Grid.toRows)
private def box19567_1_gram3_run0 : Option (Grid 12) := box19567_1_gram3_run0Rows.map Grid.ofRows
private theorem box19567_1_gram3_run0_eq : (box19567_1_gram1_right.bind (run row19567Orientation.signs 5 0x312032a9a296a3949243)) = box19567_1_gram3_run0 := by decide +kernel

private theorem box19567_1_gram3_run : box19567_1_gram1_right.bind (run row19567Orientation.signs 5 0x312032a9a296a3949243) = box19567_1_gram3_run0 :=
  box19567_1_gram3_run0_eq

def box19567_1_gram3 : Tree 12 := .close 5 0x312032a9a296a3949243
private theorem box19567_1_gram3_checked : box19567_1_gram3.checkToFrom row19567Orientation.signs (fun _ => false) box19567_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box19567_1_gram3_run (by decide +kernel)

def box19567_1_gram1 : Tree 12 := .split 7 0x639443212130a2949243321043a9 3 4 (71802982173810) box19567_1_gram2 box19567_1_gram3
private theorem box19567_1_gram1_checked : box19567_1_gram1.checkToFrom row19567Orientation.signs (fun _ => false) box19567_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box19567_1_gram1_run box19567_1_gram1_left_eq box19567_1_gram1_right_eq box19567_1_gram2_checked box19567_1_gram3_checked

private def box19567_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_1_gram0_right.bind (run row19567Orientation.signs 16 0x5021213032102153321021303210215321303210215321303210215321303210))).map Grid.toRows)
private def box19567_1_gram4_run0 : Option (Grid 12) := box19567_1_gram4_run0Rows.map Grid.ofRows
private theorem box19567_1_gram4_run0_eq : (box19567_1_gram0_right.bind (run row19567Orientation.signs 16 0x5021213032102153321021303210215321303210215321303210215321303210)) = box19567_1_gram4_run0 := by decide +kernel

private theorem box19567_1_gram4_run : box19567_1_gram0_right.bind (run row19567Orientation.signs 16 0x5021213032102153321021303210215321303210215321303210215321303210) = box19567_1_gram4_run0 :=
  box19567_1_gram4_run0_eq

private def box19567_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_1_gram4_run0 0 0 3 4 (112005162850217) false).map Grid.toRows)
private def box19567_1_gram4_left : Option (Grid 12) := box19567_1_gram4_leftRows.map Grid.ofRows
private theorem box19567_1_gram4_left_eq : splitChild? row19567Orientation.signs box19567_1_gram4_run0 0 0 3 4 (112005162850217) false = box19567_1_gram4_left := by decide +kernel

private def box19567_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_1_gram4_run0 0 0 3 4 (112005162850217) true).map Grid.toRows)
private def box19567_1_gram4_right : Option (Grid 12) := box19567_1_gram4_rightRows.map Grid.ofRows
private theorem box19567_1_gram4_right_eq : splitChild? row19567Orientation.signs box19567_1_gram4_run0 0 0 3 4 (112005162850217) true = box19567_1_gram4_right := by decide +kernel

private theorem box19567_1_gram5_run : box19567_1_gram4_left.bind (run row19567Orientation.signs 0 0x0) = box19567_1_gram4_left :=
  run_from_zero row19567Orientation.signs 0 box19567_1_gram4_left

private def box19567_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_1_gram4_left 0 0 3 9 (157065249771694) false).map Grid.toRows)
private def box19567_1_gram5_left : Option (Grid 12) := box19567_1_gram5_leftRows.map Grid.ofRows
private theorem box19567_1_gram5_left_eq : splitChild? row19567Orientation.signs box19567_1_gram4_left 0 0 3 9 (157065249771694) false = box19567_1_gram5_left := by decide +kernel

private def box19567_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_1_gram4_left 0 0 3 9 (157065249771694) true).map Grid.toRows)
private def box19567_1_gram5_right : Option (Grid 12) := box19567_1_gram5_rightRows.map Grid.ofRows
private theorem box19567_1_gram5_right_eq : splitChild? row19567Orientation.signs box19567_1_gram4_left 0 0 3 9 (157065249771694) true = box19567_1_gram5_right := by decide +kernel

private def box19567_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_1_gram5_left.bind (run row19567Orientation.signs 8 0xa062605165326394a294819392439031))).map Grid.toRows)
private def box19567_1_gram6_run0 : Option (Grid 12) := box19567_1_gram6_run0Rows.map Grid.ofRows
private theorem box19567_1_gram6_run0_eq : (box19567_1_gram5_left.bind (run row19567Orientation.signs 8 0xa062605165326394a294819392439031)) = box19567_1_gram6_run0 := by decide +kernel

private theorem box19567_1_gram6_run : box19567_1_gram5_left.bind (run row19567Orientation.signs 8 0xa062605165326394a294819392439031) = box19567_1_gram6_run0 :=
  box19567_1_gram6_run0_eq

private def box19567_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_1_gram6_run0 0 0 3 4 (65744366799136) false).map Grid.toRows)
private def box19567_1_gram6_left : Option (Grid 12) := box19567_1_gram6_leftRows.map Grid.ofRows
private theorem box19567_1_gram6_left_eq : splitChild? row19567Orientation.signs box19567_1_gram6_run0 0 0 3 4 (65744366799136) false = box19567_1_gram6_left := by decide +kernel

private def box19567_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_1_gram6_run0 0 0 3 4 (65744366799136) true).map Grid.toRows)
private def box19567_1_gram6_right : Option (Grid 12) := box19567_1_gram6_rightRows.map Grid.ofRows
private theorem box19567_1_gram6_right_eq : splitChild? row19567Orientation.signs box19567_1_gram6_run0 0 0 3 4 (65744366799136) true = box19567_1_gram6_right := by decide +kernel

private def box19567_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_1_gram6_left.bind (run row19567Orientation.signs 16 0x41a991a7a197976497837483876197a674a676a176a474a18694a19484939143))).map Grid.toRows)
private def box19567_1_gram7_run0 : Option (Grid 12) := box19567_1_gram7_run0Rows.map Grid.ofRows
private theorem box19567_1_gram7_run0_eq : (box19567_1_gram6_left.bind (run row19567Orientation.signs 16 0x41a991a7a197976497837483876197a674a676a176a474a18694a19484939143)) = box19567_1_gram7_run0 := by decide +kernel

private theorem box19567_1_gram7_run : box19567_1_gram6_left.bind (run row19567Orientation.signs 16 0x41a991a7a197976497837483876197a674a676a176a474a18694a19484939143) = box19567_1_gram7_run0 :=
  box19567_1_gram7_run0_eq

def box19567_1_gram7 : Tree 12 := .close 16 0x41a991a7a197976497837483876197a674a676a176a474a18694a19484939143
private theorem box19567_1_gram7_checked : box19567_1_gram7.checkToFrom row19567Orientation.signs (fun _ => false) box19567_1_gram6_left = true :=
  Tree.checkToFrom_close_eq box19567_1_gram7_run (by decide +kernel)

private def box19567_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_1_gram6_right.bind (run row19567Orientation.signs 32 0xa37070a990a8a398a0989783a87370818731a890814390628490a894609490626052a342a042502184902130a296609421539243906260523240a394a0946094924390434031))).map Grid.toRows)
private def box19567_1_gram8_run0 : Option (Grid 12) := box19567_1_gram8_run0Rows.map Grid.ofRows
private theorem box19567_1_gram8_run0_eq : (box19567_1_gram6_right.bind (run row19567Orientation.signs 32 0xa37070a990a8a398a0989783a87370818731a890814390628490a894609490626052a342a042502184902130a296609421539243906260523240a394a0946094924390434031)) = box19567_1_gram8_run0 := by decide +kernel

private def box19567_1_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_1_gram8_run0.bind (run row19567Orientation.signs 3 0xa37070a990a8))).map Grid.toRows)
private def box19567_1_gram8_run32 : Option (Grid 12) := box19567_1_gram8_run32Rows.map Grid.ofRows
private theorem box19567_1_gram8_run32_eq : (box19567_1_gram8_run0.bind (run row19567Orientation.signs 3 0xa37070a990a8)) = box19567_1_gram8_run32 := by decide +kernel

private theorem box19567_1_gram8_run : box19567_1_gram6_right.bind (run row19567Orientation.signs 35 0xa37070a990a8a398a0989783a87370818731a890814390628490a894609490626052a342a042502184902130a296609421539243906260523240a394a0946094924390434031) = box19567_1_gram8_run32 :=
  run_from_eq row19567Orientation.signs 32 3 0xa37070a990a8a398a0989783a87370818731a890814390628490a894609490626052a342a042502184902130a296609421539243906260523240a394a0946094924390434031 box19567_1_gram8_run0_eq (box19567_1_gram8_run32_eq)

def box19567_1_gram8 : Tree 12 := .close 35 0xa37070a990a8a398a0989783a87370818731a890814390628490a894609490626052a342a042502184902130a296609421539243906260523240a394a0946094924390434031
private theorem box19567_1_gram8_checked : box19567_1_gram8.checkToFrom row19567Orientation.signs (fun _ => false) box19567_1_gram6_right = true :=
  Tree.checkToFrom_close_eq box19567_1_gram8_run (by decide +kernel)

def box19567_1_gram6 : Tree 12 := .split 8 0xa062605165326394a294819392439031 3 4 (65744366799136) box19567_1_gram7 box19567_1_gram8
private theorem box19567_1_gram6_checked : box19567_1_gram6.checkToFrom row19567Orientation.signs (fun _ => false) box19567_1_gram5_left = true :=
  Tree.checkToFrom_split_eq box19567_1_gram6_run box19567_1_gram6_left_eq box19567_1_gram6_right_eq box19567_1_gram7_checked box19567_1_gram8_checked

private def box19567_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_1_gram5_right.bind (run row19567Orientation.signs 2 0x81939143))).map Grid.toRows)
private def box19567_1_gram9_run0 : Option (Grid 12) := box19567_1_gram9_run0Rows.map Grid.ofRows
private theorem box19567_1_gram9_run0_eq : (box19567_1_gram5_right.bind (run row19567Orientation.signs 2 0x81939143)) = box19567_1_gram9_run0 := by decide +kernel

private theorem box19567_1_gram9_run : box19567_1_gram5_right.bind (run row19567Orientation.signs 2 0x81939143) = box19567_1_gram9_run0 :=
  box19567_1_gram9_run0_eq

private def box19567_1_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_1_gram9_run0 0 0 3 4 (65744366799136) false).map Grid.toRows)
private def box19567_1_gram9_left : Option (Grid 12) := box19567_1_gram9_leftRows.map Grid.ofRows
private theorem box19567_1_gram9_left_eq : splitChild? row19567Orientation.signs box19567_1_gram9_run0 0 0 3 4 (65744366799136) false = box19567_1_gram9_left := by decide +kernel

private def box19567_1_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_1_gram9_run0 0 0 3 4 (65744366799136) true).map Grid.toRows)
private def box19567_1_gram9_right : Option (Grid 12) := box19567_1_gram9_rightRows.map Grid.ofRows
private theorem box19567_1_gram9_right_eq : splitChild? row19567Orientation.signs box19567_1_gram9_run0 0 0 3 4 (65744366799136) true = box19567_1_gram9_right := by decide +kernel

private def box19567_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_1_gram9_left.bind (run row19567Orientation.signs 12 0xa197978397a187619764976376a174a16394a19491436341))).map Grid.toRows)
private def box19567_1_gram10_run0 : Option (Grid 12) := box19567_1_gram10_run0Rows.map Grid.ofRows
private theorem box19567_1_gram10_run0_eq : (box19567_1_gram9_left.bind (run row19567Orientation.signs 12 0xa197978397a187619764976376a174a16394a19491436341)) = box19567_1_gram10_run0 := by decide +kernel

private theorem box19567_1_gram10_run : box19567_1_gram9_left.bind (run row19567Orientation.signs 12 0xa197978397a187619764976376a174a16394a19491436341) = box19567_1_gram10_run0 :=
  box19567_1_gram10_run0_eq

def box19567_1_gram10 : Tree 12 := .close 12 0xa197978397a187619764976376a174a16394a19491436341
private theorem box19567_1_gram10_checked : box19567_1_gram10.checkToFrom row19567Orientation.signs (fun _ => false) box19567_1_gram9_left = true :=
  Tree.checkToFrom_close_eq box19567_1_gram10_run (by decide +kernel)

private def box19567_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_1_gram9_right.bind (run row19567Orientation.signs 20 0xa1979176978397a187619764976376a174a1a1646152653263212130324086946394a19484934031))).map Grid.toRows)
private def box19567_1_gram11_run0 : Option (Grid 12) := box19567_1_gram11_run0Rows.map Grid.ofRows
private theorem box19567_1_gram11_run0_eq : (box19567_1_gram9_right.bind (run row19567Orientation.signs 20 0xa1979176978397a187619764976376a174a1a1646152653263212130324086946394a19484934031)) = box19567_1_gram11_run0 := by decide +kernel

private theorem box19567_1_gram11_run : box19567_1_gram9_right.bind (run row19567Orientation.signs 20 0xa1979176978397a187619764976376a174a1a1646152653263212130324086946394a19484934031) = box19567_1_gram11_run0 :=
  box19567_1_gram11_run0_eq

def box19567_1_gram11 : Tree 12 := .close 20 0xa1979176978397a187619764976376a174a1a1646152653263212130324086946394a19484934031
private theorem box19567_1_gram11_checked : box19567_1_gram11.checkToFrom row19567Orientation.signs (fun _ => false) box19567_1_gram9_right = true :=
  Tree.checkToFrom_close_eq box19567_1_gram11_run (by decide +kernel)

def box19567_1_gram9 : Tree 12 := .split 2 0x81939143 3 4 (65744366799136) box19567_1_gram10 box19567_1_gram11
private theorem box19567_1_gram9_checked : box19567_1_gram9.checkToFrom row19567Orientation.signs (fun _ => false) box19567_1_gram5_right = true :=
  Tree.checkToFrom_split_eq box19567_1_gram9_run box19567_1_gram9_left_eq box19567_1_gram9_right_eq box19567_1_gram10_checked box19567_1_gram11_checked

def box19567_1_gram5 : Tree 12 := .split 0 0x0 3 9 (157065249771694) box19567_1_gram6 box19567_1_gram9
private theorem box19567_1_gram5_checked : box19567_1_gram5.checkToFrom row19567Orientation.signs (fun _ => false) box19567_1_gram4_left = true :=
  Tree.checkToFrom_split_eq box19567_1_gram5_run box19567_1_gram5_left_eq box19567_1_gram5_right_eq box19567_1_gram6_checked box19567_1_gram9_checked

private theorem box19567_1_gram12_run : box19567_1_gram4_right.bind (run row19567Orientation.signs 0 0x0) = box19567_1_gram4_right :=
  run_from_zero row19567Orientation.signs 0 box19567_1_gram4_right

private def box19567_1_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_1_gram4_right 0 0 3 9 (157065249771694) false).map Grid.toRows)
private def box19567_1_gram12_left : Option (Grid 12) := box19567_1_gram12_leftRows.map Grid.ofRows
private theorem box19567_1_gram12_left_eq : splitChild? row19567Orientation.signs box19567_1_gram4_right 0 0 3 9 (157065249771694) false = box19567_1_gram12_left := by decide +kernel

private def box19567_1_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_1_gram4_right 0 0 3 9 (157065249771694) true).map Grid.toRows)
private def box19567_1_gram12_right : Option (Grid 12) := box19567_1_gram12_rightRows.map Grid.ofRows
private theorem box19567_1_gram12_right_eq : splitChild? row19567Orientation.signs box19567_1_gram4_right 0 0 3 9 (157065249771694) true = box19567_1_gram12_right := by decide +kernel

private def box19567_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_1_gram12_left.bind (run row19567Orientation.signs 9 0x215353626342653232414231432143a96394))).map Grid.toRows)
private def box19567_1_gram13_run0 : Option (Grid 12) := box19567_1_gram13_run0Rows.map Grid.ofRows
private theorem box19567_1_gram13_run0_eq : (box19567_1_gram12_left.bind (run row19567Orientation.signs 9 0x215353626342653232414231432143a96394)) = box19567_1_gram13_run0 := by decide +kernel

private theorem box19567_1_gram13_run : box19567_1_gram12_left.bind (run row19567Orientation.signs 9 0x215353626342653232414231432143a96394) = box19567_1_gram13_run0 :=
  box19567_1_gram13_run0_eq

def box19567_1_gram13 : Tree 12 := .close 9 0x215353626342653232414231432143a96394
private theorem box19567_1_gram13_checked : box19567_1_gram13.checkToFrom row19567Orientation.signs (fun _ => false) box19567_1_gram12_left = true :=
  Tree.checkToFrom_close_eq box19567_1_gram13_run (by decide +kernel)

private def box19567_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_1_gram12_right.bind (run row19567Orientation.signs 1 0x6394))).map Grid.toRows)
private def box19567_1_gram14_run0 : Option (Grid 12) := box19567_1_gram14_run0Rows.map Grid.ofRows
private theorem box19567_1_gram14_run0_eq : (box19567_1_gram12_right.bind (run row19567Orientation.signs 1 0x6394)) = box19567_1_gram14_run0 := by decide +kernel

private theorem box19567_1_gram14_run : box19567_1_gram12_right.bind (run row19567Orientation.signs 1 0x6394) = box19567_1_gram14_run0 :=
  box19567_1_gram14_run0_eq

private def box19567_1_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_1_gram14_run0 0 0 3 4 (158265958901298) false).map Grid.toRows)
private def box19567_1_gram14_left : Option (Grid 12) := box19567_1_gram14_leftRows.map Grid.ofRows
private theorem box19567_1_gram14_left_eq : splitChild? row19567Orientation.signs box19567_1_gram14_run0 0 0 3 4 (158265958901298) false = box19567_1_gram14_left := by decide +kernel

private def box19567_1_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19567Orientation.signs box19567_1_gram14_run0 0 0 3 4 (158265958901298) true).map Grid.toRows)
private def box19567_1_gram14_right : Option (Grid 12) := box19567_1_gram14_rightRows.map Grid.ofRows
private theorem box19567_1_gram14_right_eq : splitChild? row19567Orientation.signs box19567_1_gram14_run0 0 0 3 4 (158265958901298) true = box19567_1_gram14_right := by decide +kernel

private def box19567_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_1_gram14_left.bind (run row19567Orientation.signs 7 0x2153536263426532324142314321))).map Grid.toRows)
private def box19567_1_gram15_run0 : Option (Grid 12) := box19567_1_gram15_run0Rows.map Grid.ofRows
private theorem box19567_1_gram15_run0_eq : (box19567_1_gram14_left.bind (run row19567Orientation.signs 7 0x2153536263426532324142314321)) = box19567_1_gram15_run0 := by decide +kernel

private theorem box19567_1_gram15_run : box19567_1_gram14_left.bind (run row19567Orientation.signs 7 0x2153536263426532324142314321) = box19567_1_gram15_run0 :=
  box19567_1_gram15_run0_eq

def box19567_1_gram15 : Tree 12 := .close 7 0x2153536263426532324142314321
private theorem box19567_1_gram15_checked : box19567_1_gram15.checkToFrom row19567Orientation.signs (fun _ => false) box19567_1_gram14_left = true :=
  Tree.checkToFrom_close_eq box19567_1_gram15_run (by decide +kernel)

private def box19567_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19567_1_gram14_right.bind (run row19567Orientation.signs 5 0x40323241423140314321))).map Grid.toRows)
private def box19567_1_gram16_run0 : Option (Grid 12) := box19567_1_gram16_run0Rows.map Grid.ofRows
private theorem box19567_1_gram16_run0_eq : (box19567_1_gram14_right.bind (run row19567Orientation.signs 5 0x40323241423140314321)) = box19567_1_gram16_run0 := by decide +kernel

private theorem box19567_1_gram16_run : box19567_1_gram14_right.bind (run row19567Orientation.signs 5 0x40323241423140314321) = box19567_1_gram16_run0 :=
  box19567_1_gram16_run0_eq

def box19567_1_gram16 : Tree 12 := .close 5 0x40323241423140314321
private theorem box19567_1_gram16_checked : box19567_1_gram16.checkToFrom row19567Orientation.signs (fun _ => false) box19567_1_gram14_right = true :=
  Tree.checkToFrom_close_eq box19567_1_gram16_run (by decide +kernel)

def box19567_1_gram14 : Tree 12 := .split 1 0x6394 3 4 (158265958901298) box19567_1_gram15 box19567_1_gram16
private theorem box19567_1_gram14_checked : box19567_1_gram14.checkToFrom row19567Orientation.signs (fun _ => false) box19567_1_gram12_right = true :=
  Tree.checkToFrom_split_eq box19567_1_gram14_run box19567_1_gram14_left_eq box19567_1_gram14_right_eq box19567_1_gram15_checked box19567_1_gram16_checked

def box19567_1_gram12 : Tree 12 := .split 0 0x0 3 9 (157065249771694) box19567_1_gram13 box19567_1_gram14
private theorem box19567_1_gram12_checked : box19567_1_gram12.checkToFrom row19567Orientation.signs (fun _ => false) box19567_1_gram4_right = true :=
  Tree.checkToFrom_split_eq box19567_1_gram12_run box19567_1_gram12_left_eq box19567_1_gram12_right_eq box19567_1_gram13_checked box19567_1_gram14_checked

def box19567_1_gram4 : Tree 12 := .split 16 0x5021213032102153321021303210215321303210215321303210215321303210 3 4 (112005162850217) box19567_1_gram5 box19567_1_gram12
private theorem box19567_1_gram4_checked : box19567_1_gram4.checkToFrom row19567Orientation.signs (fun _ => false) box19567_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box19567_1_gram4_run box19567_1_gram4_left_eq box19567_1_gram4_right_eq box19567_1_gram5_checked box19567_1_gram12_checked

def box19567_1_gram0 : Tree 12 := .split 10 0x21533210215321303210a1742153635121303210 3 9 (109603744591009) box19567_1_gram1 box19567_1_gram4
private theorem box19567_1_gram0_checked : box19567_1_gram0.checkToFrom row19567Orientation.signs (fun _ => false) box19567_1_start = true :=
  Tree.checkToFrom_split_eq box19567_1_gram0_run box19567_1_gram0_left_eq box19567_1_gram0_right_eq box19567_1_gram1_checked box19567_1_gram4_checked

def box19567_1 : CoherenceTree 12 := .box box19567_1_gram0

theorem box19567_1_checked : box19567_1.withAngles row19567Pattern row19567Orientation.signs row19567Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row19567Pattern) (s := row19567Orientation.signs) (cuts := row19567Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box19567_1_gram0)
    box19567_1_start_eq box19567_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
