module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part25.Row11302Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part25.Row11302Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11302 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11302_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11302Pattern row11302Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box11302_5_start : Option (Grid 12) := box11302_5_startRows.map Grid.ofRows
private theorem box11302_5_start_eq : (some (angleStart row11302Pattern row11302Cuts (205635062673177, 206004498580110))) = box11302_5_start := by decide +kernel

private def box11302_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_5_start.bind (run row11302Orientation.signs 5 0x53203210925465422140))).map Grid.toRows)
private def box11302_5_gram0_run0 : Option (Grid 12) := box11302_5_gram0_run0Rows.map Grid.ofRows
private theorem box11302_5_gram0_run0_eq : (box11302_5_start.bind (run row11302Orientation.signs 5 0x53203210925465422140)) = box11302_5_gram0_run0 := by decide +kernel

private theorem box11302_5_gram0_run : box11302_5_start.bind (run row11302Orientation.signs 5 0x53203210925465422140) = box11302_5_gram0_run0 :=
  box11302_5_gram0_run0_eq

private def box11302_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_5_gram0_run0 0 0 3 6 (112494026408898) false).map Grid.toRows)
private def box11302_5_gram0_left : Option (Grid 12) := box11302_5_gram0_leftRows.map Grid.ofRows
private theorem box11302_5_gram0_left_eq : splitChild? row11302Orientation.signs box11302_5_gram0_run0 0 0 3 6 (112494026408898) false = box11302_5_gram0_left := by decide +kernel

private def box11302_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_5_gram0_run0 0 0 3 6 (112494026408898) true).map Grid.toRows)
private def box11302_5_gram0_right : Option (Grid 12) := box11302_5_gram0_rightRows.map Grid.ofRows
private theorem box11302_5_gram0_right_eq : splitChild? row11302Orientation.signs box11302_5_gram0_run0 0 0 3 6 (112494026408898) true = box11302_5_gram0_right := by decide +kernel

private def box11302_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_5_gram0_left.bind (run row11302Orientation.signs 1 0x5362))).map Grid.toRows)
private def box11302_5_gram1_run0 : Option (Grid 12) := box11302_5_gram1_run0Rows.map Grid.ofRows
private theorem box11302_5_gram1_run0_eq : (box11302_5_gram0_left.bind (run row11302Orientation.signs 1 0x5362)) = box11302_5_gram1_run0 := by decide +kernel

private theorem box11302_5_gram1_run : box11302_5_gram0_left.bind (run row11302Orientation.signs 1 0x5362) = box11302_5_gram1_run0 :=
  box11302_5_gram1_run0_eq

private def box11302_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_5_gram1_run0 0 0 3 4 (101186307127954) false).map Grid.toRows)
private def box11302_5_gram1_left : Option (Grid 12) := box11302_5_gram1_leftRows.map Grid.ofRows
private theorem box11302_5_gram1_left_eq : splitChild? row11302Orientation.signs box11302_5_gram1_run0 0 0 3 4 (101186307127954) false = box11302_5_gram1_left := by decide +kernel

private def box11302_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_5_gram1_run0 0 0 3 4 (101186307127954) true).map Grid.toRows)
private def box11302_5_gram1_right : Option (Grid 12) := box11302_5_gram1_rightRows.map Grid.ofRows
private theorem box11302_5_gram1_right_eq : splitChild? row11302Orientation.signs box11302_5_gram1_run0 0 0 3 4 (101186307127954) true = box11302_5_gram1_right := by decide +kernel

private def box11302_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_5_gram1_left.bind (run row11302Orientation.signs 3 0x854050424031))).map Grid.toRows)
private def box11302_5_gram2_run0 : Option (Grid 12) := box11302_5_gram2_run0Rows.map Grid.ofRows
private theorem box11302_5_gram2_run0_eq : (box11302_5_gram1_left.bind (run row11302Orientation.signs 3 0x854050424031)) = box11302_5_gram2_run0 := by decide +kernel

private theorem box11302_5_gram2_run : box11302_5_gram1_left.bind (run row11302Orientation.signs 3 0x854050424031) = box11302_5_gram2_run0 :=
  box11302_5_gram2_run0_eq

private def box11302_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_5_gram2_run0 0 0 3 6 (65738790323292) false).map Grid.toRows)
private def box11302_5_gram2_left : Option (Grid 12) := box11302_5_gram2_leftRows.map Grid.ofRows
private theorem box11302_5_gram2_left_eq : splitChild? row11302Orientation.signs box11302_5_gram2_run0 0 0 3 6 (65738790323292) false = box11302_5_gram2_left := by decide +kernel

private def box11302_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_5_gram2_run0 0 0 3 6 (65738790323292) true).map Grid.toRows)
private def box11302_5_gram2_right : Option (Grid 12) := box11302_5_gram2_rightRows.map Grid.ofRows
private theorem box11302_5_gram2_right_eq : splitChild? row11302Orientation.signs box11302_5_gram2_run0 0 0 3 6 (65738790323292) true = box11302_5_gram2_right := by decide +kernel

private def box11302_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_5_gram2_left.bind (run row11302Orientation.signs 32 0x84318421432121303210218682953254845285428261213032105398928685428261824121303254321053988295854021404081843193648163506260326031))).map Grid.toRows)
private def box11302_5_gram3_run0 : Option (Grid 12) := box11302_5_gram3_run0Rows.map Grid.ofRows
private theorem box11302_5_gram3_run0_eq : (box11302_5_gram2_left.bind (run row11302Orientation.signs 32 0x84318421432121303210218682953254845285428261213032105398928685428261824121303254321053988295854021404081843193648163506260326031)) = box11302_5_gram3_run0 := by decide +kernel

private theorem box11302_5_gram3_run : box11302_5_gram2_left.bind (run row11302Orientation.signs 32 0x84318421432121303210218682953254845285428261213032105398928685428261824121303254321053988295854021404081843193648163506260326031) = box11302_5_gram3_run0 :=
  box11302_5_gram3_run0_eq

def box11302_5_gram3 : Tree 12 := .close 32 0x84318421432121303210218682953254845285428261213032105398928685428261824121303254321053988295854021404081843193648163506260326031
private theorem box11302_5_gram3_checked : box11302_5_gram3.checkToFrom row11302Orientation.signs (fun _ => false) box11302_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box11302_5_gram3_run (by decide +kernel)

private def box11302_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_5_gram2_right.bind (run row11302Orientation.signs 1 0x8761))).map Grid.toRows)
private def box11302_5_gram4_run0 : Option (Grid 12) := box11302_5_gram4_run0Rows.map Grid.ofRows
private theorem box11302_5_gram4_run0_eq : (box11302_5_gram2_right.bind (run row11302Orientation.signs 1 0x8761)) = box11302_5_gram4_run0 := by decide +kernel

private theorem box11302_5_gram4_run : box11302_5_gram2_right.bind (run row11302Orientation.signs 1 0x8761) = box11302_5_gram4_run0 :=
  box11302_5_gram4_run0_eq

private def box11302_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_5_gram4_run0 0 0 3 4 (60084930682820) false).map Grid.toRows)
private def box11302_5_gram4_left : Option (Grid 12) := box11302_5_gram4_leftRows.map Grid.ofRows
private theorem box11302_5_gram4_left_eq : splitChild? row11302Orientation.signs box11302_5_gram4_run0 0 0 3 4 (60084930682820) false = box11302_5_gram4_left := by decide +kernel

private def box11302_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_5_gram4_run0 0 0 3 4 (60084930682820) true).map Grid.toRows)
private def box11302_5_gram4_right : Option (Grid 12) := box11302_5_gram4_rightRows.map Grid.ofRows
private theorem box11302_5_gram4_right_eq : splitChild? row11302Orientation.signs box11302_5_gram4_run0 0 0 3 4 (60084930682820) true = box11302_5_gram4_right := by decide +kernel

private def box11302_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_5_gram4_left.bind (run row11302Orientation.signs 32 0x403143214230213043984098936432548453906280625342326190416031632143212130321053988295936432546082854253426032403282619241823143212130321082953254827391629271726121305398325453428540324053989364814350424031))).map Grid.toRows)
private def box11302_5_gram5_run0 : Option (Grid 12) := box11302_5_gram5_run0Rows.map Grid.ofRows
private theorem box11302_5_gram5_run0_eq : (box11302_5_gram4_left.bind (run row11302Orientation.signs 32 0x403143214230213043984098936432548453906280625342326190416031632143212130321053988295936432546082854253426032403282619241823143212130321082953254827391629271726121305398325453428540324053989364814350424031)) = box11302_5_gram5_run0 := by decide +kernel

private def box11302_5_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_5_gram5_run0.bind (run row11302Orientation.signs 19 0x4031432142302130439840989364325484539062806253423261904160316321432121303210))).map Grid.toRows)
private def box11302_5_gram5_run32 : Option (Grid 12) := box11302_5_gram5_run32Rows.map Grid.ofRows
private theorem box11302_5_gram5_run32_eq : (box11302_5_gram5_run0.bind (run row11302Orientation.signs 19 0x4031432142302130439840989364325484539062806253423261904160316321432121303210)) = box11302_5_gram5_run32 := by decide +kernel

private theorem box11302_5_gram5_run : box11302_5_gram4_left.bind (run row11302Orientation.signs 51 0x403143214230213043984098936432548453906280625342326190416031632143212130321053988295936432546082854253426032403282619241823143212130321082953254827391629271726121305398325453428540324053989364814350424031) = box11302_5_gram5_run32 :=
  run_from_eq row11302Orientation.signs 32 19 0x403143214230213043984098936432548453906280625342326190416031632143212130321053988295936432546082854253426032403282619241823143212130321082953254827391629271726121305398325453428540324053989364814350424031 box11302_5_gram5_run0_eq (box11302_5_gram5_run32_eq)

def box11302_5_gram5 : Tree 12 := .close 51 0x403143214230213043984098936432548453906280625342326190416031632143212130321053988295936432546082854253426032403282619241823143212130321082953254827391629271726121305398325453428540324053989364814350424031
private theorem box11302_5_gram5_checked : box11302_5_gram5.checkToFrom row11302Orientation.signs (fun _ => false) box11302_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box11302_5_gram5_run (by decide +kernel)

private def box11302_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_5_gram4_right.bind (run row11302Orientation.signs 11 0x86208295827372639243603285403240936450424031))).map Grid.toRows)
private def box11302_5_gram6_run0 : Option (Grid 12) := box11302_5_gram6_run0Rows.map Grid.ofRows
private theorem box11302_5_gram6_run0_eq : (box11302_5_gram4_right.bind (run row11302Orientation.signs 11 0x86208295827372639243603285403240936450424031)) = box11302_5_gram6_run0 := by decide +kernel

private theorem box11302_5_gram6_run : box11302_5_gram4_right.bind (run row11302Orientation.signs 11 0x86208295827372639243603285403240936450424031) = box11302_5_gram6_run0 :=
  box11302_5_gram6_run0_eq

def box11302_5_gram6 : Tree 12 := .close 11 0x86208295827372639243603285403240936450424031
private theorem box11302_5_gram6_checked : box11302_5_gram6.checkToFrom row11302Orientation.signs (fun _ => false) box11302_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box11302_5_gram6_run (by decide +kernel)

def box11302_5_gram4 : Tree 12 := .split 1 0x8761 3 4 (60084930682820) box11302_5_gram5 box11302_5_gram6
private theorem box11302_5_gram4_checked : box11302_5_gram4.checkToFrom row11302Orientation.signs (fun _ => false) box11302_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box11302_5_gram4_run box11302_5_gram4_left_eq box11302_5_gram4_right_eq box11302_5_gram5_checked box11302_5_gram6_checked

def box11302_5_gram2 : Tree 12 := .split 3 0x854050424031 3 6 (65738790323292) box11302_5_gram3 box11302_5_gram4
private theorem box11302_5_gram2_checked : box11302_5_gram2.checkToFrom row11302Orientation.signs (fun _ => false) box11302_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box11302_5_gram2_run box11302_5_gram2_left_eq box11302_5_gram2_right_eq box11302_5_gram3_checked box11302_5_gram4_checked

private def box11302_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_5_gram1_right.bind (run row11302Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11302_5_gram7_run0 : Option (Grid 12) := box11302_5_gram7_run0Rows.map Grid.ofRows
private theorem box11302_5_gram7_run0_eq : (box11302_5_gram1_right.bind (run row11302Orientation.signs 1 0x3041)) = box11302_5_gram7_run0 := by decide +kernel

private theorem box11302_5_gram7_run : box11302_5_gram1_right.bind (run row11302Orientation.signs 1 0x3041) = box11302_5_gram7_run0 :=
  box11302_5_gram7_run0_eq

def box11302_5_gram7 : Tree 12 := .close 1 0x3041
private theorem box11302_5_gram7_checked : box11302_5_gram7.checkToFrom row11302Orientation.signs (fun _ => false) box11302_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box11302_5_gram7_run (by decide +kernel)

def box11302_5_gram1 : Tree 12 := .split 1 0x5362 3 4 (101186307127954) box11302_5_gram2 box11302_5_gram7
private theorem box11302_5_gram1_checked : box11302_5_gram1.checkToFrom row11302Orientation.signs (fun _ => false) box11302_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box11302_5_gram1_run box11302_5_gram1_left_eq box11302_5_gram1_right_eq box11302_5_gram2_checked box11302_5_gram7_checked

private def box11302_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_5_gram0_right.bind (run row11302Orientation.signs 1 0x4362))).map Grid.toRows)
private def box11302_5_gram8_run0 : Option (Grid 12) := box11302_5_gram8_run0Rows.map Grid.ofRows
private theorem box11302_5_gram8_run0_eq : (box11302_5_gram0_right.bind (run row11302Orientation.signs 1 0x4362)) = box11302_5_gram8_run0 := by decide +kernel

private theorem box11302_5_gram8_run : box11302_5_gram0_right.bind (run row11302Orientation.signs 1 0x4362) = box11302_5_gram8_run0 :=
  box11302_5_gram8_run0_eq

private def box11302_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_5_gram8_run0 0 0 3 4 (73675383744862) false).map Grid.toRows)
private def box11302_5_gram8_left : Option (Grid 12) := box11302_5_gram8_leftRows.map Grid.ofRows
private theorem box11302_5_gram8_left_eq : splitChild? row11302Orientation.signs box11302_5_gram8_run0 0 0 3 4 (73675383744862) false = box11302_5_gram8_left := by decide +kernel

private def box11302_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_5_gram8_run0 0 0 3 4 (73675383744862) true).map Grid.toRows)
private def box11302_5_gram8_right : Option (Grid 12) := box11302_5_gram8_rightRows.map Grid.ofRows
private theorem box11302_5_gram8_right_eq : splitChild? row11302Orientation.signs box11302_5_gram8_run0 0 0 3 4 (73675383744862) true = box11302_5_gram8_right := by decide +kernel

private def box11302_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_5_gram8_left.bind (run row11302Orientation.signs 4 0x3240639450424031))).map Grid.toRows)
private def box11302_5_gram9_run0 : Option (Grid 12) := box11302_5_gram9_run0Rows.map Grid.ofRows
private theorem box11302_5_gram9_run0_eq : (box11302_5_gram8_left.bind (run row11302Orientation.signs 4 0x3240639450424031)) = box11302_5_gram9_run0 := by decide +kernel

private theorem box11302_5_gram9_run : box11302_5_gram8_left.bind (run row11302Orientation.signs 4 0x3240639450424031) = box11302_5_gram9_run0 :=
  box11302_5_gram9_run0_eq

private def box11302_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_5_gram9_run0 0 0 3 6 (144230278712650) false).map Grid.toRows)
private def box11302_5_gram9_left : Option (Grid 12) := box11302_5_gram9_leftRows.map Grid.ofRows
private theorem box11302_5_gram9_left_eq : splitChild? row11302Orientation.signs box11302_5_gram9_run0 0 0 3 6 (144230278712650) false = box11302_5_gram9_left := by decide +kernel

private def box11302_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_5_gram9_run0 0 0 3 6 (144230278712650) true).map Grid.toRows)
private def box11302_5_gram9_right : Option (Grid 12) := box11302_5_gram9_rightRows.map Grid.ofRows
private theorem box11302_5_gram9_right_eq : splitChild? row11302Orientation.signs box11302_5_gram9_run0 0 0 3 6 (144230278712650) true = box11302_5_gram9_right := by decide +kernel

private def box11302_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_5_gram9_left.bind (run row11302Orientation.signs 1 0x8163))).map Grid.toRows)
private def box11302_5_gram10_run0 : Option (Grid 12) := box11302_5_gram10_run0Rows.map Grid.ofRows
private theorem box11302_5_gram10_run0_eq : (box11302_5_gram9_left.bind (run row11302Orientation.signs 1 0x8163)) = box11302_5_gram10_run0 := by decide +kernel

private theorem box11302_5_gram10_run : box11302_5_gram9_left.bind (run row11302Orientation.signs 1 0x8163) = box11302_5_gram10_run0 :=
  box11302_5_gram10_run0_eq

private def box11302_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_5_gram10_run0 0 0 3 4 (46329468991274) false).map Grid.toRows)
private def box11302_5_gram10_left : Option (Grid 12) := box11302_5_gram10_leftRows.map Grid.ofRows
private theorem box11302_5_gram10_left_eq : splitChild? row11302Orientation.signs box11302_5_gram10_run0 0 0 3 4 (46329468991274) false = box11302_5_gram10_left := by decide +kernel

private def box11302_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_5_gram10_run0 0 0 3 4 (46329468991274) true).map Grid.toRows)
private def box11302_5_gram10_right : Option (Grid 12) := box11302_5_gram10_rightRows.map Grid.ofRows
private theorem box11302_5_gram10_right_eq : splitChild? row11302Orientation.signs box11302_5_gram10_run0 0 0 3 4 (46329468991274) true = box11302_5_gram10_right := by decide +kernel

private def box11302_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_5_gram10_left.bind (run row11302Orientation.signs 19 0x8261213032102130325453428231213082953254924391438540324053989364504284314031))).map Grid.toRows)
private def box11302_5_gram11_run0 : Option (Grid 12) := box11302_5_gram11_run0Rows.map Grid.ofRows
private theorem box11302_5_gram11_run0_eq : (box11302_5_gram10_left.bind (run row11302Orientation.signs 19 0x8261213032102130325453428231213082953254924391438540324053989364504284314031)) = box11302_5_gram11_run0 := by decide +kernel

private theorem box11302_5_gram11_run : box11302_5_gram10_left.bind (run row11302Orientation.signs 19 0x8261213032102130325453428231213082953254924391438540324053989364504284314031) = box11302_5_gram11_run0 :=
  box11302_5_gram11_run0_eq

private def box11302_5_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_5_gram11_run0 0 0 3 6 (128362152560774) false).map Grid.toRows)
private def box11302_5_gram11_left : Option (Grid 12) := box11302_5_gram11_leftRows.map Grid.ofRows
private theorem box11302_5_gram11_left_eq : splitChild? row11302Orientation.signs box11302_5_gram11_run0 0 0 3 6 (128362152560774) false = box11302_5_gram11_left := by decide +kernel

private def box11302_5_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11302Orientation.signs box11302_5_gram11_run0 0 0 3 6 (128362152560774) true).map Grid.toRows)
private def box11302_5_gram11_right : Option (Grid 12) := box11302_5_gram11_rightRows.map Grid.ofRows
private theorem box11302_5_gram11_right_eq : splitChild? row11302Orientation.signs box11302_5_gram11_run0 0 0 3 6 (128362152560774) true = box11302_5_gram11_right := by decide +kernel

private def box11302_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_5_gram11_left.bind (run row11302Orientation.signs 16 0x8095908550438562906250629041658082605398936440636543604360826031))).map Grid.toRows)
private def box11302_5_gram12_run0 : Option (Grid 12) := box11302_5_gram12_run0Rows.map Grid.ofRows
private theorem box11302_5_gram12_run0_eq : (box11302_5_gram11_left.bind (run row11302Orientation.signs 16 0x8095908550438562906250629041658082605398936440636543604360826031)) = box11302_5_gram12_run0 := by decide +kernel

private theorem box11302_5_gram12_run : box11302_5_gram11_left.bind (run row11302Orientation.signs 16 0x8095908550438562906250629041658082605398936440636543604360826031) = box11302_5_gram12_run0 :=
  box11302_5_gram12_run0_eq

def box11302_5_gram12 : Tree 12 := .close 16 0x8095908550438562906250629041658082605398936440636543604360826031
private theorem box11302_5_gram12_checked : box11302_5_gram12.checkToFrom row11302Orientation.signs (fun _ => false) box11302_5_gram11_left = true :=
  Tree.checkToFrom_close_eq box11302_5_gram12_run (by decide +kernel)

private def box11302_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_5_gram11_right.bind (run row11302Orientation.signs 17 0x86528241842165808260845086308130213032646083846342638063654360826031))).map Grid.toRows)
private def box11302_5_gram13_run0 : Option (Grid 12) := box11302_5_gram13_run0Rows.map Grid.ofRows
private theorem box11302_5_gram13_run0_eq : (box11302_5_gram11_right.bind (run row11302Orientation.signs 17 0x86528241842165808260845086308130213032646083846342638063654360826031)) = box11302_5_gram13_run0 := by decide +kernel

private theorem box11302_5_gram13_run : box11302_5_gram11_right.bind (run row11302Orientation.signs 17 0x86528241842165808260845086308130213032646083846342638063654360826031) = box11302_5_gram13_run0 :=
  box11302_5_gram13_run0_eq

def box11302_5_gram13 : Tree 12 := .close 17 0x86528241842165808260845086308130213032646083846342638063654360826031
private theorem box11302_5_gram13_checked : box11302_5_gram13.checkToFrom row11302Orientation.signs (fun _ => false) box11302_5_gram11_right = true :=
  Tree.checkToFrom_close_eq box11302_5_gram13_run (by decide +kernel)

def box11302_5_gram11 : Tree 12 := .split 19 0x8261213032102130325453428231213082953254924391438540324053989364504284314031 3 6 (128362152560774) box11302_5_gram12 box11302_5_gram13
private theorem box11302_5_gram11_checked : box11302_5_gram11.checkToFrom row11302Orientation.signs (fun _ => false) box11302_5_gram10_left = true :=
  Tree.checkToFrom_split_eq box11302_5_gram11_run box11302_5_gram11_left_eq box11302_5_gram11_right_eq box11302_5_gram12_checked box11302_5_gram13_checked

private def box11302_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_5_gram10_right.bind (run row11302Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11302_5_gram14_run0 : Option (Grid 12) := box11302_5_gram14_run0Rows.map Grid.ofRows
private theorem box11302_5_gram14_run0_eq : (box11302_5_gram10_right.bind (run row11302Orientation.signs 3 0x432032644031)) = box11302_5_gram14_run0 := by decide +kernel

private theorem box11302_5_gram14_run : box11302_5_gram10_right.bind (run row11302Orientation.signs 3 0x432032644031) = box11302_5_gram14_run0 :=
  box11302_5_gram14_run0_eq

def box11302_5_gram14 : Tree 12 := .close 3 0x432032644031
private theorem box11302_5_gram14_checked : box11302_5_gram14.checkToFrom row11302Orientation.signs (fun _ => false) box11302_5_gram10_right = true :=
  Tree.checkToFrom_close_eq box11302_5_gram14_run (by decide +kernel)

def box11302_5_gram10 : Tree 12 := .split 1 0x8163 3 4 (46329468991274) box11302_5_gram11 box11302_5_gram14
private theorem box11302_5_gram10_checked : box11302_5_gram10.checkToFrom row11302Orientation.signs (fun _ => false) box11302_5_gram9_left = true :=
  Tree.checkToFrom_split_eq box11302_5_gram10_run box11302_5_gram10_left_eq box11302_5_gram10_right_eq box11302_5_gram11_checked box11302_5_gram14_checked

private def box11302_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_5_gram9_right.bind (run row11302Orientation.signs 29 0x85428241842184504230213032105098829532649043906250426032403292418241324180314031432185402130936432646083846391638163))).map Grid.toRows)
private def box11302_5_gram15_run0 : Option (Grid 12) := box11302_5_gram15_run0Rows.map Grid.ofRows
private theorem box11302_5_gram15_run0_eq : (box11302_5_gram9_right.bind (run row11302Orientation.signs 29 0x85428241842184504230213032105098829532649043906250426032403292418241324180314031432185402130936432646083846391638163)) = box11302_5_gram15_run0 := by decide +kernel

private theorem box11302_5_gram15_run : box11302_5_gram9_right.bind (run row11302Orientation.signs 29 0x85428241842184504230213032105098829532649043906250426032403292418241324180314031432185402130936432646083846391638163) = box11302_5_gram15_run0 :=
  box11302_5_gram15_run0_eq

def box11302_5_gram15 : Tree 12 := .close 29 0x85428241842184504230213032105098829532649043906250426032403292418241324180314031432185402130936432646083846391638163
private theorem box11302_5_gram15_checked : box11302_5_gram15.checkToFrom row11302Orientation.signs (fun _ => false) box11302_5_gram9_right = true :=
  Tree.checkToFrom_close_eq box11302_5_gram15_run (by decide +kernel)

def box11302_5_gram9 : Tree 12 := .split 4 0x3240639450424031 3 6 (144230278712650) box11302_5_gram10 box11302_5_gram15
private theorem box11302_5_gram9_checked : box11302_5_gram9.checkToFrom row11302Orientation.signs (fun _ => false) box11302_5_gram8_left = true :=
  Tree.checkToFrom_split_eq box11302_5_gram9_run box11302_5_gram9_left_eq box11302_5_gram9_right_eq box11302_5_gram10_checked box11302_5_gram15_checked

private def box11302_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11302_5_gram8_right.bind (run row11302Orientation.signs 2 0x31203264))).map Grid.toRows)
private def box11302_5_gram16_run0 : Option (Grid 12) := box11302_5_gram16_run0Rows.map Grid.ofRows
private theorem box11302_5_gram16_run0_eq : (box11302_5_gram8_right.bind (run row11302Orientation.signs 2 0x31203264)) = box11302_5_gram16_run0 := by decide +kernel

private theorem box11302_5_gram16_run : box11302_5_gram8_right.bind (run row11302Orientation.signs 2 0x31203264) = box11302_5_gram16_run0 :=
  box11302_5_gram16_run0_eq

def box11302_5_gram16 : Tree 12 := .close 2 0x31203264
private theorem box11302_5_gram16_checked : box11302_5_gram16.checkToFrom row11302Orientation.signs (fun _ => false) box11302_5_gram8_right = true :=
  Tree.checkToFrom_close_eq box11302_5_gram16_run (by decide +kernel)

def box11302_5_gram8 : Tree 12 := .split 1 0x4362 3 4 (73675383744862) box11302_5_gram9 box11302_5_gram16
private theorem box11302_5_gram8_checked : box11302_5_gram8.checkToFrom row11302Orientation.signs (fun _ => false) box11302_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box11302_5_gram8_run box11302_5_gram8_left_eq box11302_5_gram8_right_eq box11302_5_gram9_checked box11302_5_gram16_checked

def box11302_5_gram0 : Tree 12 := .split 5 0x53203210925465422140 3 6 (112494026408898) box11302_5_gram1 box11302_5_gram8
private theorem box11302_5_gram0_checked : box11302_5_gram0.checkToFrom row11302Orientation.signs (fun _ => false) box11302_5_start = true :=
  Tree.checkToFrom_split_eq box11302_5_gram0_run box11302_5_gram0_left_eq box11302_5_gram0_right_eq box11302_5_gram1_checked box11302_5_gram8_checked

def box11302_5 : CoherenceTree 12 := .box box11302_5_gram0

theorem box11302_5_checked : box11302_5.withAngles row11302Pattern row11302Orientation.signs row11302Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11302Pattern) (s := row11302Orientation.signs) (cuts := row11302Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box11302_5_gram0)
    box11302_5_start_eq box11302_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
