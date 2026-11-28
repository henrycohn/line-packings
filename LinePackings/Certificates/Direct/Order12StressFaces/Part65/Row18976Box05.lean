module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18976Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18976Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18976 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18976_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18976Pattern row18976Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box18976_5_start : Option (Grid 12) := box18976_5_startRows.map Grid.ofRows
private theorem box18976_5_start_eq : (some (angleStart row18976Pattern row18976Cuts (205635062673177, 206004498580110))) = box18976_5_start := by decide +kernel

private def box18976_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_5_start.bind (run row18976Orientation.signs 12 0x615265322130321021532130321021532130321061532153))).map Grid.toRows)
private def box18976_5_gram0_run0 : Option (Grid 12) := box18976_5_gram0_run0Rows.map Grid.ofRows
private theorem box18976_5_gram0_run0_eq : (box18976_5_start.bind (run row18976Orientation.signs 12 0x615265322130321021532130321021532130321061532153)) = box18976_5_gram0_run0 := by decide +kernel

private theorem box18976_5_gram0_run : box18976_5_start.bind (run row18976Orientation.signs 12 0x615265322130321021532130321021532130321061532153) = box18976_5_gram0_run0 :=
  box18976_5_gram0_run0_eq

private def box18976_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_5_gram0_run0 0 0 4 5 (114756288986714) false).map Grid.toRows)
private def box18976_5_gram0_left : Option (Grid 12) := box18976_5_gram0_leftRows.map Grid.ofRows
private theorem box18976_5_gram0_left_eq : splitChild? row18976Orientation.signs box18976_5_gram0_run0 0 0 4 5 (114756288986714) false = box18976_5_gram0_left := by decide +kernel

private def box18976_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_5_gram0_run0 0 0 4 5 (114756288986714) true).map Grid.toRows)
private def box18976_5_gram0_right : Option (Grid 12) := box18976_5_gram0_rightRows.map Grid.ofRows
private theorem box18976_5_gram0_right_eq : splitChild? row18976Orientation.signs box18976_5_gram0_run0 0 0 4 5 (114756288986714) true = box18976_5_gram0_right := by decide +kernel

private def box18976_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_5_gram0_left.bind (run row18976Orientation.signs 16 0x3210436581636453215365326132213032102153213032102153435121303210))).map Grid.toRows)
private def box18976_5_gram1_run0 : Option (Grid 12) := box18976_5_gram1_run0Rows.map Grid.ofRows
private theorem box18976_5_gram1_run0_eq : (box18976_5_gram0_left.bind (run row18976Orientation.signs 16 0x3210436581636453215365326132213032102153213032102153435121303210)) = box18976_5_gram1_run0 := by decide +kernel

private theorem box18976_5_gram1_run : box18976_5_gram0_left.bind (run row18976Orientation.signs 16 0x3210436581636453215365326132213032102153213032102153435121303210) = box18976_5_gram1_run0 :=
  box18976_5_gram1_run0_eq

private def box18976_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_5_gram1_run0 0 0 3 4 (143730754449633) false).map Grid.toRows)
private def box18976_5_gram1_left : Option (Grid 12) := box18976_5_gram1_leftRows.map Grid.ofRows
private theorem box18976_5_gram1_left_eq : splitChild? row18976Orientation.signs box18976_5_gram1_run0 0 0 3 4 (143730754449633) false = box18976_5_gram1_left := by decide +kernel

private def box18976_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_5_gram1_run0 0 0 3 4 (143730754449633) true).map Grid.toRows)
private def box18976_5_gram1_right : Option (Grid 12) := box18976_5_gram1_rightRows.map Grid.ofRows
private theorem box18976_5_gram1_right_eq : splitChild? row18976Orientation.signs box18976_5_gram1_run0 0 0 3 4 (143730754449633) true = box18976_5_gram1_right := by decide +kernel

private def box18976_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_5_gram1_left.bind (run row18976Orientation.signs 32 0x50646054546364536543506265326032403132104365608453646354546321636453654365325031403150213210436561846354546364532153814365325341))).map Grid.toRows)
private def box18976_5_gram2_run0 : Option (Grid 12) := box18976_5_gram2_run0Rows.map Grid.ofRows
private theorem box18976_5_gram2_run0_eq : (box18976_5_gram1_left.bind (run row18976Orientation.signs 32 0x50646054546364536543506265326032403132104365608453646354546321636453654365325031403150213210436561846354546364532153814365325341)) = box18976_5_gram2_run0 := by decide +kernel

private theorem box18976_5_gram2_run : box18976_5_gram1_left.bind (run row18976Orientation.signs 32 0x50646054546364536543506265326032403132104365608453646354546321636453654365325031403150213210436561846354546364532153814365325341) = box18976_5_gram2_run0 :=
  box18976_5_gram2_run0_eq

def box18976_5_gram2 : Tree 12 := .close 32 0x50646054546364536543506265326032403132104365608453646354546321636453654365325031403150213210436561846354546364532153814365325341
private theorem box18976_5_gram2_checked : box18976_5_gram2.checkToFrom row18976Orientation.signs (fun _ => false) box18976_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box18976_5_gram2_run (by decide +kernel)

private def box18976_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_5_gram1_right.bind (run row18976Orientation.signs 1 0x8143))).map Grid.toRows)
private def box18976_5_gram3_run0 : Option (Grid 12) := box18976_5_gram3_run0Rows.map Grid.ofRows
private theorem box18976_5_gram3_run0_eq : (box18976_5_gram1_right.bind (run row18976Orientation.signs 1 0x8143)) = box18976_5_gram3_run0 := by decide +kernel

private theorem box18976_5_gram3_run : box18976_5_gram1_right.bind (run row18976Orientation.signs 1 0x8143) = box18976_5_gram3_run0 :=
  box18976_5_gram3_run0_eq

private def box18976_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_5_gram3_run0 0 0 4 5 (69132184190016) false).map Grid.toRows)
private def box18976_5_gram3_left : Option (Grid 12) := box18976_5_gram3_leftRows.map Grid.ofRows
private theorem box18976_5_gram3_left_eq : splitChild? row18976Orientation.signs box18976_5_gram3_run0 0 0 4 5 (69132184190016) false = box18976_5_gram3_left := by decide +kernel

private def box18976_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_5_gram3_run0 0 0 4 5 (69132184190016) true).map Grid.toRows)
private def box18976_5_gram3_right : Option (Grid 12) := box18976_5_gram3_rightRows.map Grid.ofRows
private theorem box18976_5_gram3_right_eq : splitChild? row18976Orientation.signs box18976_5_gram3_run0 0 0 4 5 (69132184190016) true = box18976_5_gram3_right := by decide +kernel

private theorem box18976_5_gram4_run : box18976_5_gram3_left.bind (run row18976Orientation.signs 0 0x0) = box18976_5_gram3_left :=
  run_from_zero row18976Orientation.signs 0 box18976_5_gram3_left

private def box18976_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_5_gram3_left 0 0 3 4 (174867626514871) false).map Grid.toRows)
private def box18976_5_gram4_left : Option (Grid 12) := box18976_5_gram4_leftRows.map Grid.ofRows
private theorem box18976_5_gram4_left_eq : splitChild? row18976Orientation.signs box18976_5_gram3_left 0 0 3 4 (174867626514871) false = box18976_5_gram4_left := by decide +kernel

private def box18976_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_5_gram3_left 0 0 3 4 (174867626514871) true).map Grid.toRows)
private def box18976_5_gram4_right : Option (Grid 12) := box18976_5_gram4_rightRows.map Grid.ofRows
private theorem box18976_5_gram4_right_eq : splitChild? row18976Orientation.signs box18976_5_gram3_left 0 0 3 4 (174867626514871) true = box18976_5_gram4_right := by decide +kernel

private def box18976_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_5_gram4_left.bind (run row18976Orientation.signs 10 0x6320326560845364635464536543653253414031))).map Grid.toRows)
private def box18976_5_gram5_run0 : Option (Grid 12) := box18976_5_gram5_run0Rows.map Grid.ofRows
private theorem box18976_5_gram5_run0_eq : (box18976_5_gram4_left.bind (run row18976Orientation.signs 10 0x6320326560845364635464536543653253414031)) = box18976_5_gram5_run0 := by decide +kernel

private theorem box18976_5_gram5_run : box18976_5_gram4_left.bind (run row18976Orientation.signs 10 0x6320326560845364635464536543653253414031) = box18976_5_gram5_run0 :=
  box18976_5_gram5_run0_eq

def box18976_5_gram5 : Tree 12 := .close 10 0x6320326560845364635464536543653253414031
private theorem box18976_5_gram5_checked : box18976_5_gram5.checkToFrom row18976Orientation.signs (fun _ => false) box18976_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box18976_5_gram5_run (by decide +kernel)

private def box18976_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_5_gram4_right.bind (run row18976Orientation.signs 12 0x418381636132632121303210618421638140618481434031))).map Grid.toRows)
private def box18976_5_gram6_run0 : Option (Grid 12) := box18976_5_gram6_run0Rows.map Grid.ofRows
private theorem box18976_5_gram6_run0_eq : (box18976_5_gram4_right.bind (run row18976Orientation.signs 12 0x418381636132632121303210618421638140618481434031)) = box18976_5_gram6_run0 := by decide +kernel

private theorem box18976_5_gram6_run : box18976_5_gram4_right.bind (run row18976Orientation.signs 12 0x418381636132632121303210618421638140618481434031) = box18976_5_gram6_run0 :=
  box18976_5_gram6_run0_eq

def box18976_5_gram6 : Tree 12 := .close 12 0x418381636132632121303210618421638140618481434031
private theorem box18976_5_gram6_checked : box18976_5_gram6.checkToFrom row18976Orientation.signs (fun _ => false) box18976_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box18976_5_gram6_run (by decide +kernel)

def box18976_5_gram4 : Tree 12 := .split 0 0x0 3 4 (174867626514871) box18976_5_gram5 box18976_5_gram6
private theorem box18976_5_gram4_checked : box18976_5_gram4.checkToFrom row18976Orientation.signs (fun _ => false) box18976_5_gram3_left = true :=
  Tree.checkToFrom_split_eq box18976_5_gram4_run box18976_5_gram4_left_eq box18976_5_gram4_right_eq box18976_5_gram5_checked box18976_5_gram6_checked

private def box18976_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_5_gram3_right.bind (run row18976Orientation.signs 19 0x4286643182656184816321536532613260326431854032106184215350212130321021535341))).map Grid.toRows)
private def box18976_5_gram7_run0 : Option (Grid 12) := box18976_5_gram7_run0Rows.map Grid.ofRows
private theorem box18976_5_gram7_run0_eq : (box18976_5_gram3_right.bind (run row18976Orientation.signs 19 0x4286643182656184816321536532613260326431854032106184215350212130321021535341)) = box18976_5_gram7_run0 := by decide +kernel

private theorem box18976_5_gram7_run : box18976_5_gram3_right.bind (run row18976Orientation.signs 19 0x4286643182656184816321536532613260326431854032106184215350212130321021535341) = box18976_5_gram7_run0 :=
  box18976_5_gram7_run0_eq

private def box18976_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_5_gram7_run0 0 0 3 4 (174867626514871) false).map Grid.toRows)
private def box18976_5_gram7_left : Option (Grid 12) := box18976_5_gram7_leftRows.map Grid.ofRows
private theorem box18976_5_gram7_left_eq : splitChild? row18976Orientation.signs box18976_5_gram7_run0 0 0 3 4 (174867626514871) false = box18976_5_gram7_left := by decide +kernel

private def box18976_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_5_gram7_run0 0 0 3 4 (174867626514871) true).map Grid.toRows)
private def box18976_5_gram7_right : Option (Grid 12) := box18976_5_gram7_rightRows.map Grid.ofRows
private theorem box18976_5_gram7_right_eq : splitChild? row18976Orientation.signs box18976_5_gram7_run0 0 0 3 4 (174867626514871) true = box18976_5_gram7_right := by decide +kernel

private def box18976_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_5_gram7_left.bind (run row18976Orientation.signs 19 0x6432326163214260213064203210428661846084215382438143534164314231403121303210))).map Grid.toRows)
private def box18976_5_gram8_run0 : Option (Grid 12) := box18976_5_gram8_run0Rows.map Grid.ofRows
private theorem box18976_5_gram8_run0_eq : (box18976_5_gram7_left.bind (run row18976Orientation.signs 19 0x6432326163214260213064203210428661846084215382438143534164314231403121303210)) = box18976_5_gram8_run0 := by decide +kernel

private theorem box18976_5_gram8_run : box18976_5_gram7_left.bind (run row18976Orientation.signs 19 0x6432326163214260213064203210428661846084215382438143534164314231403121303210) = box18976_5_gram8_run0 :=
  box18976_5_gram8_run0_eq

def box18976_5_gram8 : Tree 12 := .close 19 0x6432326163214260213064203210428661846084215382438143534164314231403121303210
private theorem box18976_5_gram8_checked : box18976_5_gram8.checkToFrom row18976Orientation.signs (fun _ => false) box18976_5_gram7_left = true :=
  Tree.checkToFrom_close_eq box18976_5_gram8_run (by decide +kernel)

private def box18976_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_5_gram7_right.bind (run row18976Orientation.signs 9 0x816361326321213032106184215381435341))).map Grid.toRows)
private def box18976_5_gram9_run0 : Option (Grid 12) := box18976_5_gram9_run0Rows.map Grid.ofRows
private theorem box18976_5_gram9_run0_eq : (box18976_5_gram7_right.bind (run row18976Orientation.signs 9 0x816361326321213032106184215381435341)) = box18976_5_gram9_run0 := by decide +kernel

private theorem box18976_5_gram9_run : box18976_5_gram7_right.bind (run row18976Orientation.signs 9 0x816361326321213032106184215381435341) = box18976_5_gram9_run0 :=
  box18976_5_gram9_run0_eq

def box18976_5_gram9 : Tree 12 := .close 9 0x816361326321213032106184215381435341
private theorem box18976_5_gram9_checked : box18976_5_gram9.checkToFrom row18976Orientation.signs (fun _ => false) box18976_5_gram7_right = true :=
  Tree.checkToFrom_close_eq box18976_5_gram9_run (by decide +kernel)

def box18976_5_gram7 : Tree 12 := .split 19 0x4286643182656184816321536532613260326431854032106184215350212130321021535341 3 4 (174867626514871) box18976_5_gram8 box18976_5_gram9
private theorem box18976_5_gram7_checked : box18976_5_gram7.checkToFrom row18976Orientation.signs (fun _ => false) box18976_5_gram3_right = true :=
  Tree.checkToFrom_split_eq box18976_5_gram7_run box18976_5_gram7_left_eq box18976_5_gram7_right_eq box18976_5_gram8_checked box18976_5_gram9_checked

def box18976_5_gram3 : Tree 12 := .split 1 0x8143 4 5 (69132184190016) box18976_5_gram4 box18976_5_gram7
private theorem box18976_5_gram3_checked : box18976_5_gram3.checkToFrom row18976Orientation.signs (fun _ => false) box18976_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box18976_5_gram3_run box18976_5_gram3_left_eq box18976_5_gram3_right_eq box18976_5_gram4_checked box18976_5_gram7_checked

def box18976_5_gram1 : Tree 12 := .split 16 0x3210436581636453215365326132213032102153213032102153435121303210 3 4 (143730754449633) box18976_5_gram2 box18976_5_gram3
private theorem box18976_5_gram1_checked : box18976_5_gram1.checkToFrom row18976Orientation.signs (fun _ => false) box18976_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box18976_5_gram1_run box18976_5_gram1_left_eq box18976_5_gram1_right_eq box18976_5_gram2_checked box18976_5_gram3_checked

private def box18976_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_5_gram0_right.bind (run row18976Orientation.signs 17 0x61326032ba215021213032102153a152213032104253215321303210438521534251))).map Grid.toRows)
private def box18976_5_gram10_run0 : Option (Grid 12) := box18976_5_gram10_run0Rows.map Grid.ofRows
private theorem box18976_5_gram10_run0_eq : (box18976_5_gram0_right.bind (run row18976Orientation.signs 17 0x61326032ba215021213032102153a152213032104253215321303210438521534251)) = box18976_5_gram10_run0 := by decide +kernel

private theorem box18976_5_gram10_run : box18976_5_gram0_right.bind (run row18976Orientation.signs 17 0x61326032ba215021213032102153a152213032104253215321303210438521534251) = box18976_5_gram10_run0 :=
  box18976_5_gram10_run0_eq

private def box18976_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_5_gram10_run0 0 0 3 4 (137704810948886) false).map Grid.toRows)
private def box18976_5_gram10_left : Option (Grid 12) := box18976_5_gram10_leftRows.map Grid.ofRows
private theorem box18976_5_gram10_left_eq : splitChild? row18976Orientation.signs box18976_5_gram10_run0 0 0 3 4 (137704810948886) false = box18976_5_gram10_left := by decide +kernel

private def box18976_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_5_gram10_run0 0 0 3 4 (137704810948886) true).map Grid.toRows)
private def box18976_5_gram10_right : Option (Grid 12) := box18976_5_gram10_rightRows.map Grid.ofRows
private theorem box18976_5_gram10_right_eq : splitChild? row18976Orientation.signs box18976_5_gram10_run0 0 0 3 4 (137704810948886) true = box18976_5_gram10_right := by decide +kernel

private def box18976_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_5_gram10_left.bind (run row18976Orientation.signs 1 0x8143))).map Grid.toRows)
private def box18976_5_gram11_run0 : Option (Grid 12) := box18976_5_gram11_run0Rows.map Grid.ofRows
private theorem box18976_5_gram11_run0_eq : (box18976_5_gram10_left.bind (run row18976Orientation.signs 1 0x8143)) = box18976_5_gram11_run0 := by decide +kernel

private theorem box18976_5_gram11_run : box18976_5_gram10_left.bind (run row18976Orientation.signs 1 0x8143) = box18976_5_gram11_run0 :=
  box18976_5_gram11_run0_eq

private def box18976_5_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_5_gram11_run0 0 0 4 5 (154951707442658) false).map Grid.toRows)
private def box18976_5_gram11_left : Option (Grid 12) := box18976_5_gram11_leftRows.map Grid.ofRows
private theorem box18976_5_gram11_left_eq : splitChild? row18976Orientation.signs box18976_5_gram11_run0 0 0 4 5 (154951707442658) false = box18976_5_gram11_left := by decide +kernel

private def box18976_5_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_5_gram11_run0 0 0 4 5 (154951707442658) true).map Grid.toRows)
private def box18976_5_gram11_right : Option (Grid 12) := box18976_5_gram11_rightRows.map Grid.ofRows
private theorem box18976_5_gram11_right_eq : splitChild? row18976Orientation.signs box18976_5_gram11_run0 0 0 4 5 (154951707442658) true = box18976_5_gram11_right := by decide +kernel

private def box18976_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_5_gram11_left.bind (run row18976Orientation.signs 2 0x61846453))).map Grid.toRows)
private def box18976_5_gram12_run0 : Option (Grid 12) := box18976_5_gram12_run0Rows.map Grid.ofRows
private theorem box18976_5_gram12_run0_eq : (box18976_5_gram11_left.bind (run row18976Orientation.signs 2 0x61846453)) = box18976_5_gram12_run0 := by decide +kernel

private theorem box18976_5_gram12_run : box18976_5_gram11_left.bind (run row18976Orientation.signs 2 0x61846453) = box18976_5_gram12_run0 :=
  box18976_5_gram12_run0_eq

private def box18976_5_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_5_gram12_run0 0 0 3 4 (103554967133274) false).map Grid.toRows)
private def box18976_5_gram12_left : Option (Grid 12) := box18976_5_gram12_leftRows.map Grid.ofRows
private theorem box18976_5_gram12_left_eq : splitChild? row18976Orientation.signs box18976_5_gram12_run0 0 0 3 4 (103554967133274) false = box18976_5_gram12_left := by decide +kernel

private def box18976_5_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18976Orientation.signs box18976_5_gram12_run0 0 0 3 4 (103554967133274) true).map Grid.toRows)
private def box18976_5_gram12_right : Option (Grid 12) := box18976_5_gram12_rightRows.map Grid.ofRows
private theorem box18976_5_gram12_right_eq : splitChild? row18976Orientation.signs box18976_5_gram12_run0 0 0 3 4 (103554967133274) true = box18976_5_gram12_right := by decide +kernel

private def box18976_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_5_gram12_left.bind (run row18976Orientation.signs 21 0xa496a694a632a432324063b8a3b7b6854263ba536453b643b34265323240426342538543b34153414031))).map Grid.toRows)
private def box18976_5_gram13_run0 : Option (Grid 12) := box18976_5_gram13_run0Rows.map Grid.ofRows
private theorem box18976_5_gram13_run0_eq : (box18976_5_gram12_left.bind (run row18976Orientation.signs 21 0xa496a694a632a432324063b8a3b7b6854263ba536453b643b34265323240426342538543b34153414031)) = box18976_5_gram13_run0 := by decide +kernel

private theorem box18976_5_gram13_run : box18976_5_gram12_left.bind (run row18976Orientation.signs 21 0xa496a694a632a432324063b8a3b7b6854263ba536453b643b34265323240426342538543b34153414031) = box18976_5_gram13_run0 :=
  box18976_5_gram13_run0_eq

def box18976_5_gram13 : Tree 12 := .close 21 0xa496a694a632a432324063b8a3b7b6854263ba536453b643b34265323240426342538543b34153414031
private theorem box18976_5_gram13_checked : box18976_5_gram13.checkToFrom row18976Orientation.signs (fun _ => false) box18976_5_gram12_left = true :=
  Tree.checkToFrom_close_eq box18976_5_gram13_run (by decide +kernel)

private def box18976_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_5_gram12_right.bind (run row18976Orientation.signs 16 0x6432423163214321426021303210618460844263425321538143534164314031))).map Grid.toRows)
private def box18976_5_gram14_run0 : Option (Grid 12) := box18976_5_gram14_run0Rows.map Grid.ofRows
private theorem box18976_5_gram14_run0_eq : (box18976_5_gram12_right.bind (run row18976Orientation.signs 16 0x6432423163214321426021303210618460844263425321538143534164314031)) = box18976_5_gram14_run0 := by decide +kernel

private theorem box18976_5_gram14_run : box18976_5_gram12_right.bind (run row18976Orientation.signs 16 0x6432423163214321426021303210618460844263425321538143534164314031) = box18976_5_gram14_run0 :=
  box18976_5_gram14_run0_eq

def box18976_5_gram14 : Tree 12 := .close 16 0x6432423163214321426021303210618460844263425321538143534164314031
private theorem box18976_5_gram14_checked : box18976_5_gram14.checkToFrom row18976Orientation.signs (fun _ => false) box18976_5_gram12_right = true :=
  Tree.checkToFrom_close_eq box18976_5_gram14_run (by decide +kernel)

def box18976_5_gram12 : Tree 12 := .split 2 0x61846453 3 4 (103554967133274) box18976_5_gram13 box18976_5_gram14
private theorem box18976_5_gram12_checked : box18976_5_gram12.checkToFrom row18976Orientation.signs (fun _ => false) box18976_5_gram11_left = true :=
  Tree.checkToFrom_split_eq box18976_5_gram12_run box18976_5_gram12_left_eq box18976_5_gram12_right_eq box18976_5_gram13_checked box18976_5_gram14_checked

private def box18976_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_5_gram11_right.bind (run row18976Orientation.signs 6 0x543232515341423143855483))).map Grid.toRows)
private def box18976_5_gram15_run0 : Option (Grid 12) := box18976_5_gram15_run0Rows.map Grid.ofRows
private theorem box18976_5_gram15_run0_eq : (box18976_5_gram11_right.bind (run row18976Orientation.signs 6 0x543232515341423143855483)) = box18976_5_gram15_run0 := by decide +kernel

private theorem box18976_5_gram15_run : box18976_5_gram11_right.bind (run row18976Orientation.signs 6 0x543232515341423143855483) = box18976_5_gram15_run0 :=
  box18976_5_gram15_run0_eq

def box18976_5_gram15 : Tree 12 := .close 6 0x543232515341423143855483
private theorem box18976_5_gram15_checked : box18976_5_gram15.checkToFrom row18976Orientation.signs (fun _ => false) box18976_5_gram11_right = true :=
  Tree.checkToFrom_close_eq box18976_5_gram15_run (by decide +kernel)

def box18976_5_gram11 : Tree 12 := .split 1 0x8143 4 5 (154951707442658) box18976_5_gram12 box18976_5_gram15
private theorem box18976_5_gram11_checked : box18976_5_gram11.checkToFrom row18976Orientation.signs (fun _ => false) box18976_5_gram10_left = true :=
  Tree.checkToFrom_split_eq box18976_5_gram11_run box18976_5_gram11_left_eq box18976_5_gram11_right_eq box18976_5_gram12_checked box18976_5_gram15_checked

private def box18976_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18976_5_gram10_right.bind (run row18976Orientation.signs 26 0x642064a9428660848254a452a63264324051643142315031213043103210a3b742532153b352543240515341b254543242314031))).map Grid.toRows)
private def box18976_5_gram16_run0 : Option (Grid 12) := box18976_5_gram16_run0Rows.map Grid.ofRows
private theorem box18976_5_gram16_run0_eq : (box18976_5_gram10_right.bind (run row18976Orientation.signs 26 0x642064a9428660848254a452a63264324051643142315031213043103210a3b742532153b352543240515341b254543242314031)) = box18976_5_gram16_run0 := by decide +kernel

private theorem box18976_5_gram16_run : box18976_5_gram10_right.bind (run row18976Orientation.signs 26 0x642064a9428660848254a452a63264324051643142315031213043103210a3b742532153b352543240515341b254543242314031) = box18976_5_gram16_run0 :=
  box18976_5_gram16_run0_eq

def box18976_5_gram16 : Tree 12 := .close 26 0x642064a9428660848254a452a63264324051643142315031213043103210a3b742532153b352543240515341b254543242314031
private theorem box18976_5_gram16_checked : box18976_5_gram16.checkToFrom row18976Orientation.signs (fun _ => false) box18976_5_gram10_right = true :=
  Tree.checkToFrom_close_eq box18976_5_gram16_run (by decide +kernel)

def box18976_5_gram10 : Tree 12 := .split 17 0x61326032ba215021213032102153a152213032104253215321303210438521534251 3 4 (137704810948886) box18976_5_gram11 box18976_5_gram16
private theorem box18976_5_gram10_checked : box18976_5_gram10.checkToFrom row18976Orientation.signs (fun _ => false) box18976_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box18976_5_gram10_run box18976_5_gram10_left_eq box18976_5_gram10_right_eq box18976_5_gram11_checked box18976_5_gram16_checked

def box18976_5_gram0 : Tree 12 := .split 12 0x615265322130321021532130321021532130321061532153 4 5 (114756288986714) box18976_5_gram1 box18976_5_gram10
private theorem box18976_5_gram0_checked : box18976_5_gram0.checkToFrom row18976Orientation.signs (fun _ => false) box18976_5_start = true :=
  Tree.checkToFrom_split_eq box18976_5_gram0_run box18976_5_gram0_left_eq box18976_5_gram0_right_eq box18976_5_gram1_checked box18976_5_gram10_checked

def box18976_5 : CoherenceTree 12 := .box box18976_5_gram0

theorem box18976_5_checked : box18976_5.withAngles row18976Pattern row18976Orientation.signs row18976Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18976Pattern) (s := row18976Orientation.signs) (cuts := row18976Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box18976_5_gram0)
    box18976_5_start_eq box18976_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
