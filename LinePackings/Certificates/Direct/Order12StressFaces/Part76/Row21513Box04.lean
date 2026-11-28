module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21513Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21513Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21513 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21513_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21513Pattern row21513Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box21513_4_start : Option (Grid 12) := box21513_4_startRows.map Grid.ofRows
private theorem box21513_4_start_eq : (some (angleStart row21513Pattern row21513Cuts (205265626766245, 205635062673177))) = box21513_4_start := by decide +kernel

private def box21513_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_4_start.bind (run row21513Orientation.signs 12 0x543242312130321021534230213032102153328021303210))).map Grid.toRows)
private def box21513_4_gram0_run0 : Option (Grid 12) := box21513_4_gram0_run0Rows.map Grid.ofRows
private theorem box21513_4_gram0_run0_eq : (box21513_4_start.bind (run row21513Orientation.signs 12 0x543242312130321021534230213032102153328021303210)) = box21513_4_gram0_run0 := by decide +kernel

private theorem box21513_4_gram0_run : box21513_4_start.bind (run row21513Orientation.signs 12 0x543242312130321021534230213032102153328021303210) = box21513_4_gram0_run0 :=
  box21513_4_gram0_run0_eq

private def box21513_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_4_gram0_run0 0 0 4 7 (-111770001300544) false).map Grid.toRows)
private def box21513_4_gram0_left : Option (Grid 12) := box21513_4_gram0_leftRows.map Grid.ofRows
private theorem box21513_4_gram0_left_eq : splitChild? row21513Orientation.signs box21513_4_gram0_run0 0 0 4 7 (-111770001300544) false = box21513_4_gram0_left := by decide +kernel

private def box21513_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_4_gram0_run0 0 0 4 7 (-111770001300544) true).map Grid.toRows)
private def box21513_4_gram0_right : Option (Grid 12) := box21513_4_gram0_rightRows.map Grid.ofRows
private theorem box21513_4_gram0_right_eq : splitChild? row21513Orientation.signs box21513_4_gram0_run0 0 0 4 7 (-111770001300544) true = box21513_4_gram0_right := by decide +kernel

private def box21513_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_4_gram0_left.bind (run row21513Orientation.signs 18 0x705454104210213032102153502121303210215321303210215321303210215321303210))).map Grid.toRows)
private def box21513_4_gram1_run0 : Option (Grid 12) := box21513_4_gram1_run0Rows.map Grid.ofRows
private theorem box21513_4_gram1_run0_eq : (box21513_4_gram0_left.bind (run row21513Orientation.signs 18 0x705454104210213032102153502121303210215321303210215321303210215321303210)) = box21513_4_gram1_run0 := by decide +kernel

private theorem box21513_4_gram1_run : box21513_4_gram0_left.bind (run row21513Orientation.signs 18 0x705454104210213032102153502121303210215321303210215321303210215321303210) = box21513_4_gram1_run0 :=
  box21513_4_gram1_run0_eq

private def box21513_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_4_gram1_run0 0 0 0 7 (117746532909676) false).map Grid.toRows)
private def box21513_4_gram1_left : Option (Grid 12) := box21513_4_gram1_leftRows.map Grid.ofRows
private theorem box21513_4_gram1_left_eq : splitChild? row21513Orientation.signs box21513_4_gram1_run0 0 0 0 7 (117746532909676) false = box21513_4_gram1_left := by decide +kernel

private def box21513_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_4_gram1_run0 0 0 0 7 (117746532909676) true).map Grid.toRows)
private def box21513_4_gram1_right : Option (Grid 12) := box21513_4_gram1_rightRows.map Grid.ofRows
private theorem box21513_4_gram1_right_eq : splitChild? row21513Orientation.signs box21513_4_gram1_run0 0 0 0 7 (117746532909676) true = box21513_4_gram1_right := by decide +kernel

private theorem box21513_4_gram2_run : box21513_4_gram1_left.bind (run row21513Orientation.signs 0 0x0) = box21513_4_gram1_left :=
  run_from_zero row21513Orientation.signs 0 box21513_4_gram1_left

private def box21513_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_4_gram1_left 0 0 4 7 (-158702531986861) false).map Grid.toRows)
private def box21513_4_gram2_left : Option (Grid 12) := box21513_4_gram2_leftRows.map Grid.ofRows
private theorem box21513_4_gram2_left_eq : splitChild? row21513Orientation.signs box21513_4_gram1_left 0 0 4 7 (-158702531986861) false = box21513_4_gram2_left := by decide +kernel

private def box21513_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_4_gram1_left 0 0 4 7 (-158702531986861) true).map Grid.toRows)
private def box21513_4_gram2_right : Option (Grid 12) := box21513_4_gram2_rightRows.map Grid.ofRows
private theorem box21513_4_gram2_right_eq : splitChild? row21513Orientation.signs box21513_4_gram1_left 0 0 4 7 (-158702531986861) true = box21513_4_gram2_right := by decide +kernel

private def box21513_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_4_gram2_left.bind (run row21513Orientation.signs 1 0x7194))).map Grid.toRows)
private def box21513_4_gram3_run0 : Option (Grid 12) := box21513_4_gram3_run0Rows.map Grid.ofRows
private theorem box21513_4_gram3_run0_eq : (box21513_4_gram2_left.bind (run row21513Orientation.signs 1 0x7194)) = box21513_4_gram3_run0 := by decide +kernel

private theorem box21513_4_gram3_run : box21513_4_gram2_left.bind (run row21513Orientation.signs 1 0x7194) = box21513_4_gram3_run0 :=
  box21513_4_gram3_run0_eq

private def box21513_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_4_gram3_run0 0 0 0 7 (74445122183821) false).map Grid.toRows)
private def box21513_4_gram3_left : Option (Grid 12) := box21513_4_gram3_leftRows.map Grid.ofRows
private theorem box21513_4_gram3_left_eq : splitChild? row21513Orientation.signs box21513_4_gram3_run0 0 0 0 7 (74445122183821) false = box21513_4_gram3_left := by decide +kernel

private def box21513_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_4_gram3_run0 0 0 0 7 (74445122183821) true).map Grid.toRows)
private def box21513_4_gram3_right : Option (Grid 12) := box21513_4_gram3_rightRows.map Grid.ofRows
private theorem box21513_4_gram3_right_eq : splitChild? row21513Orientation.signs box21513_4_gram3_run0 0 0 0 7 (74445122183821) true = box21513_4_gram3_right := by decide +kernel

private def box21513_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_4_gram3_left.bind (run row21513Orientation.signs 2 0x50415470))).map Grid.toRows)
private def box21513_4_gram4_run0 : Option (Grid 12) := box21513_4_gram4_run0Rows.map Grid.ofRows
private theorem box21513_4_gram4_run0_eq : (box21513_4_gram3_left.bind (run row21513Orientation.signs 2 0x50415470)) = box21513_4_gram4_run0 := by decide +kernel

private theorem box21513_4_gram4_run : box21513_4_gram3_left.bind (run row21513Orientation.signs 2 0x50415470) = box21513_4_gram4_run0 :=
  box21513_4_gram4_run0_eq

def box21513_4_gram4 : Tree 12 := .close 2 0x50415470
private theorem box21513_4_gram4_checked : box21513_4_gram4.checkToFrom row21513Orientation.signs (fun _ => false) box21513_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box21513_4_gram4_run (by decide +kernel)

private def box21513_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_4_gram3_right.bind (run row21513Orientation.signs 1 0x7620))).map Grid.toRows)
private def box21513_4_gram5_run0 : Option (Grid 12) := box21513_4_gram5_run0Rows.map Grid.ofRows
private theorem box21513_4_gram5_run0_eq : (box21513_4_gram3_right.bind (run row21513Orientation.signs 1 0x7620)) = box21513_4_gram5_run0 := by decide +kernel

private theorem box21513_4_gram5_run : box21513_4_gram3_right.bind (run row21513Orientation.signs 1 0x7620) = box21513_4_gram5_run0 :=
  box21513_4_gram5_run0_eq

private def box21513_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_4_gram5_run0 0 0 4 7 (-182168797330019) false).map Grid.toRows)
private def box21513_4_gram5_left : Option (Grid 12) := box21513_4_gram5_leftRows.map Grid.ofRows
private theorem box21513_4_gram5_left_eq : splitChild? row21513Orientation.signs box21513_4_gram5_run0 0 0 4 7 (-182168797330019) false = box21513_4_gram5_left := by decide +kernel

private def box21513_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_4_gram5_run0 0 0 4 7 (-182168797330019) true).map Grid.toRows)
private def box21513_4_gram5_right : Option (Grid 12) := box21513_4_gram5_rightRows.map Grid.ofRows
private theorem box21513_4_gram5_right_eq : splitChild? row21513Orientation.signs box21513_4_gram5_run0 0 0 4 7 (-182168797330019) true = box21513_4_gram5_right := by decide +kernel

private def box21513_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_4_gram5_left.bind (run row21513Orientation.signs 22 0x4210429721977195914393729562928195719341324042979174928173416540714064977194917473407140))).map Grid.toRows)
private def box21513_4_gram6_run0 : Option (Grid 12) := box21513_4_gram6_run0Rows.map Grid.ofRows
private theorem box21513_4_gram6_run0_eq : (box21513_4_gram5_left.bind (run row21513Orientation.signs 22 0x4210429721977195914393729562928195719341324042979174928173416540714064977194917473407140)) = box21513_4_gram6_run0 := by decide +kernel

private theorem box21513_4_gram6_run : box21513_4_gram5_left.bind (run row21513Orientation.signs 22 0x4210429721977195914393729562928195719341324042979174928173416540714064977194917473407140) = box21513_4_gram6_run0 :=
  box21513_4_gram6_run0_eq

def box21513_4_gram6 : Tree 12 := .close 22 0x4210429721977195914393729562928195719341324042979174928173416540714064977194917473407140
private theorem box21513_4_gram6_checked : box21513_4_gram6.checkToFrom row21513Orientation.signs (fun _ => false) box21513_4_gram5_left = true :=
  Tree.checkToFrom_close_eq box21513_4_gram6_run (by decide +kernel)

private def box21513_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_4_gram5_right.bind (run row21513Orientation.signs 2 0x50415470))).map Grid.toRows)
private def box21513_4_gram7_run0 : Option (Grid 12) := box21513_4_gram7_run0Rows.map Grid.ofRows
private theorem box21513_4_gram7_run0_eq : (box21513_4_gram5_right.bind (run row21513Orientation.signs 2 0x50415470)) = box21513_4_gram7_run0 := by decide +kernel

private theorem box21513_4_gram7_run : box21513_4_gram5_right.bind (run row21513Orientation.signs 2 0x50415470) = box21513_4_gram7_run0 :=
  box21513_4_gram7_run0_eq

def box21513_4_gram7 : Tree 12 := .close 2 0x50415470
private theorem box21513_4_gram7_checked : box21513_4_gram7.checkToFrom row21513Orientation.signs (fun _ => false) box21513_4_gram5_right = true :=
  Tree.checkToFrom_close_eq box21513_4_gram7_run (by decide +kernel)

def box21513_4_gram5 : Tree 12 := .split 1 0x7620 4 7 (-182168797330019) box21513_4_gram6 box21513_4_gram7
private theorem box21513_4_gram5_checked : box21513_4_gram5.checkToFrom row21513Orientation.signs (fun _ => false) box21513_4_gram3_right = true :=
  Tree.checkToFrom_split_eq box21513_4_gram5_run box21513_4_gram5_left_eq box21513_4_gram5_right_eq box21513_4_gram6_checked box21513_4_gram7_checked

def box21513_4_gram3 : Tree 12 := .split 1 0x7194 0 7 (74445122183821) box21513_4_gram4 box21513_4_gram5
private theorem box21513_4_gram3_checked : box21513_4_gram3.checkToFrom row21513Orientation.signs (fun _ => false) box21513_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box21513_4_gram3_run box21513_4_gram3_left_eq box21513_4_gram3_right_eq box21513_4_gram4_checked box21513_4_gram5_checked

private def box21513_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_4_gram2_right.bind (run row21513Orientation.signs 1 0x7540))).map Grid.toRows)
private def box21513_4_gram8_run0 : Option (Grid 12) := box21513_4_gram8_run0Rows.map Grid.ofRows
private theorem box21513_4_gram8_run0_eq : (box21513_4_gram2_right.bind (run row21513Orientation.signs 1 0x7540)) = box21513_4_gram8_run0 := by decide +kernel

private theorem box21513_4_gram8_run : box21513_4_gram2_right.bind (run row21513Orientation.signs 1 0x7540) = box21513_4_gram8_run0 :=
  box21513_4_gram8_run0_eq

def box21513_4_gram8 : Tree 12 := .close 1 0x7540
private theorem box21513_4_gram8_checked : box21513_4_gram8.checkToFrom row21513Orientation.signs (fun _ => false) box21513_4_gram2_right = true :=
  Tree.checkToFrom_close_eq box21513_4_gram8_run (by decide +kernel)

def box21513_4_gram2 : Tree 12 := .split 0 0x0 4 7 (-158702531986861) box21513_4_gram3 box21513_4_gram8
private theorem box21513_4_gram2_checked : box21513_4_gram2.checkToFrom row21513Orientation.signs (fun _ => false) box21513_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box21513_4_gram2_run box21513_4_gram2_left_eq box21513_4_gram2_right_eq box21513_4_gram3_checked box21513_4_gram8_checked

private theorem box21513_4_gram9_run : box21513_4_gram1_right.bind (run row21513Orientation.signs 0 0x0) = box21513_4_gram1_right :=
  run_from_zero row21513Orientation.signs 0 box21513_4_gram1_right

private def box21513_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_4_gram1_right 0 0 4 7 (-158702531986861) false).map Grid.toRows)
private def box21513_4_gram9_left : Option (Grid 12) := box21513_4_gram9_leftRows.map Grid.ofRows
private theorem box21513_4_gram9_left_eq : splitChild? row21513Orientation.signs box21513_4_gram1_right 0 0 4 7 (-158702531986861) false = box21513_4_gram9_left := by decide +kernel

private def box21513_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_4_gram1_right 0 0 4 7 (-158702531986861) true).map Grid.toRows)
private def box21513_4_gram9_right : Option (Grid 12) := box21513_4_gram9_rightRows.map Grid.ofRows
private theorem box21513_4_gram9_right_eq : splitChild? row21513Orientation.signs box21513_4_gram1_right 0 0 4 7 (-158702531986861) true = box21513_4_gram9_right := by decide +kernel

private def box21513_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_4_gram9_left.bind (run row21513Orientation.signs 32 0x6094648390838043937290726352605298427342843270329281934142317321532150216540214021305410321042978132928150213240214021304210735421433240213042104297928132402130421021533240429792819174719473407140))).map Grid.toRows)
private def box21513_4_gram10_run0 : Option (Grid 12) := box21513_4_gram10_run0Rows.map Grid.ofRows
private theorem box21513_4_gram10_run0_eq : (box21513_4_gram9_left.bind (run row21513Orientation.signs 32 0x6094648390838043937290726352605298427342843270329281934142317321532150216540214021305410321042978132928150213240214021304210735421433240213042104297928132402130421021533240429792819174719473407140)) = box21513_4_gram10_run0 := by decide +kernel

private def box21513_4_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_4_gram10_run0.bind (run row21513Orientation.signs 17 0x60946483908380439372907263526052984273428432703292819341423173215321))).map Grid.toRows)
private def box21513_4_gram10_run32 : Option (Grid 12) := box21513_4_gram10_run32Rows.map Grid.ofRows
private theorem box21513_4_gram10_run32_eq : (box21513_4_gram10_run0.bind (run row21513Orientation.signs 17 0x60946483908380439372907263526052984273428432703292819341423173215321)) = box21513_4_gram10_run32 := by decide +kernel

private theorem box21513_4_gram10_run : box21513_4_gram9_left.bind (run row21513Orientation.signs 49 0x6094648390838043937290726352605298427342843270329281934142317321532150216540214021305410321042978132928150213240214021304210735421433240213042104297928132402130421021533240429792819174719473407140) = box21513_4_gram10_run32 :=
  run_from_eq row21513Orientation.signs 32 17 0x6094648390838043937290726352605298427342843270329281934142317321532150216540214021305410321042978132928150213240214021304210735421433240213042104297928132402130421021533240429792819174719473407140 box21513_4_gram10_run0_eq (box21513_4_gram10_run32_eq)

def box21513_4_gram10 : Tree 12 := .close 49 0x6094648390838043937290726352605298427342843270329281934142317321532150216540214021305410321042978132928150213240214021304210735421433240213042104297928132402130421021533240429792819174719473407140
private theorem box21513_4_gram10_checked : box21513_4_gram10.checkToFrom row21513Orientation.signs (fun _ => false) box21513_4_gram9_left = true :=
  Tree.checkToFrom_close_eq box21513_4_gram10_run (by decide +kernel)

private theorem box21513_4_gram11_run : box21513_4_gram9_right.bind (run row21513Orientation.signs 0 0x0) = box21513_4_gram9_right :=
  run_from_zero row21513Orientation.signs 0 box21513_4_gram9_right

private def box21513_4_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_4_gram9_right 0 0 0 7 (161690797791426) false).map Grid.toRows)
private def box21513_4_gram11_left : Option (Grid 12) := box21513_4_gram11_leftRows.map Grid.ofRows
private theorem box21513_4_gram11_left_eq : splitChild? row21513Orientation.signs box21513_4_gram9_right 0 0 0 7 (161690797791426) false = box21513_4_gram11_left := by decide +kernel

private def box21513_4_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_4_gram9_right 0 0 0 7 (161690797791426) true).map Grid.toRows)
private def box21513_4_gram11_right : Option (Grid 12) := box21513_4_gram11_rightRows.map Grid.ofRows
private theorem box21513_4_gram11_right_eq : splitChild? row21513Orientation.signs box21513_4_gram9_right 0 0 0 7 (161690797791426) true = box21513_4_gram11_right := by decide +kernel

private def box21513_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_4_gram11_left.bind (run row21513Orientation.signs 7 0x2140429792819174427071407120))).map Grid.toRows)
private def box21513_4_gram12_run0 : Option (Grid 12) := box21513_4_gram12_run0Rows.map Grid.ofRows
private theorem box21513_4_gram12_run0_eq : (box21513_4_gram11_left.bind (run row21513Orientation.signs 7 0x2140429792819174427071407120)) = box21513_4_gram12_run0 := by decide +kernel

private theorem box21513_4_gram12_run : box21513_4_gram11_left.bind (run row21513Orientation.signs 7 0x2140429792819174427071407120) = box21513_4_gram12_run0 :=
  box21513_4_gram12_run0_eq

def box21513_4_gram12 : Tree 12 := .close 7 0x2140429792819174427071407120
private theorem box21513_4_gram12_checked : box21513_4_gram12.checkToFrom row21513Orientation.signs (fun _ => false) box21513_4_gram11_left = true :=
  Tree.checkToFrom_close_eq box21513_4_gram12_run (by decide +kernel)

private def box21513_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_4_gram11_right.bind (run row21513Orientation.signs 14 0x21402130321042979281214021304210214332404297928191747140))).map Grid.toRows)
private def box21513_4_gram13_run0 : Option (Grid 12) := box21513_4_gram13_run0Rows.map Grid.ofRows
private theorem box21513_4_gram13_run0_eq : (box21513_4_gram11_right.bind (run row21513Orientation.signs 14 0x21402130321042979281214021304210214332404297928191747140)) = box21513_4_gram13_run0 := by decide +kernel

private theorem box21513_4_gram13_run : box21513_4_gram11_right.bind (run row21513Orientation.signs 14 0x21402130321042979281214021304210214332404297928191747140) = box21513_4_gram13_run0 :=
  box21513_4_gram13_run0_eq

def box21513_4_gram13 : Tree 12 := .close 14 0x21402130321042979281214021304210214332404297928191747140
private theorem box21513_4_gram13_checked : box21513_4_gram13.checkToFrom row21513Orientation.signs (fun _ => false) box21513_4_gram11_right = true :=
  Tree.checkToFrom_close_eq box21513_4_gram13_run (by decide +kernel)

def box21513_4_gram11 : Tree 12 := .split 0 0x0 0 7 (161690797791426) box21513_4_gram12 box21513_4_gram13
private theorem box21513_4_gram11_checked : box21513_4_gram11.checkToFrom row21513Orientation.signs (fun _ => false) box21513_4_gram9_right = true :=
  Tree.checkToFrom_split_eq box21513_4_gram11_run box21513_4_gram11_left_eq box21513_4_gram11_right_eq box21513_4_gram12_checked box21513_4_gram13_checked

def box21513_4_gram9 : Tree 12 := .split 0 0x0 4 7 (-158702531986861) box21513_4_gram10 box21513_4_gram11
private theorem box21513_4_gram9_checked : box21513_4_gram9.checkToFrom row21513Orientation.signs (fun _ => false) box21513_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box21513_4_gram9_run box21513_4_gram9_left_eq box21513_4_gram9_right_eq box21513_4_gram10_checked box21513_4_gram11_checked

def box21513_4_gram1 : Tree 12 := .split 18 0x705454104210213032102153502121303210215321303210215321303210215321303210 0 7 (117746532909676) box21513_4_gram2 box21513_4_gram9
private theorem box21513_4_gram1_checked : box21513_4_gram1.checkToFrom row21513Orientation.signs (fun _ => false) box21513_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box21513_4_gram1_run box21513_4_gram1_left_eq box21513_4_gram1_right_eq box21513_4_gram2_checked box21513_4_gram9_checked

private def box21513_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_4_gram0_right.bind (run row21513Orientation.signs 6 0x541042105021213032102153))).map Grid.toRows)
private def box21513_4_gram14_run0 : Option (Grid 12) := box21513_4_gram14_run0Rows.map Grid.ofRows
private theorem box21513_4_gram14_run0_eq : (box21513_4_gram0_right.bind (run row21513Orientation.signs 6 0x541042105021213032102153)) = box21513_4_gram14_run0 := by decide +kernel

private theorem box21513_4_gram14_run : box21513_4_gram0_right.bind (run row21513Orientation.signs 6 0x541042105021213032102153) = box21513_4_gram14_run0 :=
  box21513_4_gram14_run0_eq

private def box21513_4_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_4_gram14_run0 0 0 4 7 (-64837470614227) false).map Grid.toRows)
private def box21513_4_gram14_left : Option (Grid 12) := box21513_4_gram14_leftRows.map Grid.ofRows
private theorem box21513_4_gram14_left_eq : splitChild? row21513Orientation.signs box21513_4_gram14_run0 0 0 4 7 (-64837470614227) false = box21513_4_gram14_left := by decide +kernel

private def box21513_4_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_4_gram14_run0 0 0 4 7 (-64837470614227) true).map Grid.toRows)
private def box21513_4_gram14_right : Option (Grid 12) := box21513_4_gram14_rightRows.map Grid.ofRows
private theorem box21513_4_gram14_right_eq : splitChild? row21513Orientation.signs box21513_4_gram14_run0 0 0 4 7 (-64837470614227) true = box21513_4_gram14_right := by decide +kernel

private def box21513_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_4_gram14_left.bind (run row21513Orientation.signs 1 0x7054))).map Grid.toRows)
private def box21513_4_gram15_run0 : Option (Grid 12) := box21513_4_gram15_run0Rows.map Grid.ofRows
private theorem box21513_4_gram15_run0_eq : (box21513_4_gram14_left.bind (run row21513Orientation.signs 1 0x7054)) = box21513_4_gram15_run0 := by decide +kernel

private theorem box21513_4_gram15_run : box21513_4_gram14_left.bind (run row21513Orientation.signs 1 0x7054) = box21513_4_gram15_run0 :=
  box21513_4_gram15_run0_eq

private def box21513_4_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_4_gram15_run0 0 0 0 7 (159710286911162) false).map Grid.toRows)
private def box21513_4_gram15_left : Option (Grid 12) := box21513_4_gram15_leftRows.map Grid.ofRows
private theorem box21513_4_gram15_left_eq : splitChild? row21513Orientation.signs box21513_4_gram15_run0 0 0 0 7 (159710286911162) false = box21513_4_gram15_left := by decide +kernel

private def box21513_4_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_4_gram15_run0 0 0 0 7 (159710286911162) true).map Grid.toRows)
private def box21513_4_gram15_right : Option (Grid 12) := box21513_4_gram15_rightRows.map Grid.ofRows
private theorem box21513_4_gram15_right_eq : splitChild? row21513Orientation.signs box21513_4_gram15_run0 0 0 0 7 (159710286911162) true = box21513_4_gram15_right := by decide +kernel

private def box21513_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_4_gram15_left.bind (run row21513Orientation.signs 2 0x54707540))).map Grid.toRows)
private def box21513_4_gram16_run0 : Option (Grid 12) := box21513_4_gram16_run0Rows.map Grid.ofRows
private theorem box21513_4_gram16_run0_eq : (box21513_4_gram15_left.bind (run row21513Orientation.signs 2 0x54707540)) = box21513_4_gram16_run0 := by decide +kernel

private theorem box21513_4_gram16_run : box21513_4_gram15_left.bind (run row21513Orientation.signs 2 0x54707540) = box21513_4_gram16_run0 :=
  box21513_4_gram16_run0_eq

def box21513_4_gram16 : Tree 12 := .close 2 0x54707540
private theorem box21513_4_gram16_checked : box21513_4_gram16.checkToFrom row21513Orientation.signs (fun _ => false) box21513_4_gram15_left = true :=
  Tree.checkToFrom_close_eq box21513_4_gram16_run (by decide +kernel)

private def box21513_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_4_gram15_right.bind (run row21513Orientation.signs 6 0x742042979281917471407120))).map Grid.toRows)
private def box21513_4_gram17_run0 : Option (Grid 12) := box21513_4_gram17_run0Rows.map Grid.ofRows
private theorem box21513_4_gram17_run0_eq : (box21513_4_gram15_right.bind (run row21513Orientation.signs 6 0x742042979281917471407120)) = box21513_4_gram17_run0 := by decide +kernel

private theorem box21513_4_gram17_run : box21513_4_gram15_right.bind (run row21513Orientation.signs 6 0x742042979281917471407120) = box21513_4_gram17_run0 :=
  box21513_4_gram17_run0_eq

def box21513_4_gram17 : Tree 12 := .close 6 0x742042979281917471407120
private theorem box21513_4_gram17_checked : box21513_4_gram17.checkToFrom row21513Orientation.signs (fun _ => false) box21513_4_gram15_right = true :=
  Tree.checkToFrom_close_eq box21513_4_gram17_run (by decide +kernel)

def box21513_4_gram15 : Tree 12 := .split 1 0x7054 0 7 (159710286911162) box21513_4_gram16 box21513_4_gram17
private theorem box21513_4_gram15_checked : box21513_4_gram15.checkToFrom row21513Orientation.signs (fun _ => false) box21513_4_gram14_left = true :=
  Tree.checkToFrom_split_eq box21513_4_gram15_run box21513_4_gram15_left_eq box21513_4_gram15_right_eq box21513_4_gram16_checked box21513_4_gram17_checked

private def box21513_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_4_gram14_right.bind (run row21513Orientation.signs 4 0x5410429750747054))).map Grid.toRows)
private def box21513_4_gram18_run0 : Option (Grid 12) := box21513_4_gram18_run0Rows.map Grid.ofRows
private theorem box21513_4_gram18_run0_eq : (box21513_4_gram14_right.bind (run row21513Orientation.signs 4 0x5410429750747054)) = box21513_4_gram18_run0 := by decide +kernel

private theorem box21513_4_gram18_run : box21513_4_gram14_right.bind (run row21513Orientation.signs 4 0x5410429750747054) = box21513_4_gram18_run0 :=
  box21513_4_gram18_run0_eq

private def box21513_4_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_4_gram18_run0 0 0 0 7 (180496019938243) false).map Grid.toRows)
private def box21513_4_gram18_left : Option (Grid 12) := box21513_4_gram18_leftRows.map Grid.ofRows
private theorem box21513_4_gram18_left_eq : splitChild? row21513Orientation.signs box21513_4_gram18_run0 0 0 0 7 (180496019938243) false = box21513_4_gram18_left := by decide +kernel

private def box21513_4_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_4_gram18_run0 0 0 0 7 (180496019938243) true).map Grid.toRows)
private def box21513_4_gram18_right : Option (Grid 12) := box21513_4_gram18_rightRows.map Grid.ofRows
private theorem box21513_4_gram18_right_eq : splitChild? row21513Orientation.signs box21513_4_gram18_run0 0 0 0 7 (180496019938243) true = box21513_4_gram18_right := by decide +kernel

private def box21513_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_4_gram18_left.bind (run row21513Orientation.signs 2 0x75407420))).map Grid.toRows)
private def box21513_4_gram19_run0 : Option (Grid 12) := box21513_4_gram19_run0Rows.map Grid.ofRows
private theorem box21513_4_gram19_run0_eq : (box21513_4_gram18_left.bind (run row21513Orientation.signs 2 0x75407420)) = box21513_4_gram19_run0 := by decide +kernel

private theorem box21513_4_gram19_run : box21513_4_gram18_left.bind (run row21513Orientation.signs 2 0x75407420) = box21513_4_gram19_run0 :=
  box21513_4_gram19_run0_eq

def box21513_4_gram19 : Tree 12 := .close 2 0x75407420
private theorem box21513_4_gram19_checked : box21513_4_gram19.checkToFrom row21513Orientation.signs (fun _ => false) box21513_4_gram18_left = true :=
  Tree.checkToFrom_close_eq box21513_4_gram19_run (by decide +kernel)

private def box21513_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_4_gram18_right.bind (run row21513Orientation.signs 4 0x4297927442707420))).map Grid.toRows)
private def box21513_4_gram20_run0 : Option (Grid 12) := box21513_4_gram20_run0Rows.map Grid.ofRows
private theorem box21513_4_gram20_run0_eq : (box21513_4_gram18_right.bind (run row21513Orientation.signs 4 0x4297927442707420)) = box21513_4_gram20_run0 := by decide +kernel

private theorem box21513_4_gram20_run : box21513_4_gram18_right.bind (run row21513Orientation.signs 4 0x4297927442707420) = box21513_4_gram20_run0 :=
  box21513_4_gram20_run0_eq

def box21513_4_gram20 : Tree 12 := .close 4 0x4297927442707420
private theorem box21513_4_gram20_checked : box21513_4_gram20.checkToFrom row21513Orientation.signs (fun _ => false) box21513_4_gram18_right = true :=
  Tree.checkToFrom_close_eq box21513_4_gram20_run (by decide +kernel)

def box21513_4_gram18 : Tree 12 := .split 4 0x5410429750747054 0 7 (180496019938243) box21513_4_gram19 box21513_4_gram20
private theorem box21513_4_gram18_checked : box21513_4_gram18.checkToFrom row21513Orientation.signs (fun _ => false) box21513_4_gram14_right = true :=
  Tree.checkToFrom_split_eq box21513_4_gram18_run box21513_4_gram18_left_eq box21513_4_gram18_right_eq box21513_4_gram19_checked box21513_4_gram20_checked

def box21513_4_gram14 : Tree 12 := .split 6 0x541042105021213032102153 4 7 (-64837470614227) box21513_4_gram15 box21513_4_gram18
private theorem box21513_4_gram14_checked : box21513_4_gram14.checkToFrom row21513Orientation.signs (fun _ => false) box21513_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box21513_4_gram14_run box21513_4_gram14_left_eq box21513_4_gram14_right_eq box21513_4_gram15_checked box21513_4_gram18_checked

def box21513_4_gram0 : Tree 12 := .split 12 0x543242312130321021534230213032102153328021303210 4 7 (-111770001300544) box21513_4_gram1 box21513_4_gram14
private theorem box21513_4_gram0_checked : box21513_4_gram0.checkToFrom row21513Orientation.signs (fun _ => false) box21513_4_start = true :=
  Tree.checkToFrom_split_eq box21513_4_gram0_run box21513_4_gram0_left_eq box21513_4_gram0_right_eq box21513_4_gram1_checked box21513_4_gram14_checked

def box21513_4 : CoherenceTree 12 := .box box21513_4_gram0

theorem box21513_4_checked : box21513_4.withAngles row21513Pattern row21513Orientation.signs row21513Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21513Pattern) (s := row21513Orientation.signs) (cuts := row21513Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box21513_4_gram0)
    box21513_4_start_eq box21513_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
