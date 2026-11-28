module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box20.Bounds

/-! # Gram checks for row 12112 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_20_gram790_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram738_right.bind (run row12112Orientation.signs 2 0x61308673))).map Grid.toRows)
private def box12112_20_gram790_run0 : Option (Grid 12) := box12112_20_gram790_run0Rows.map Grid.ofRows
private theorem box12112_20_gram790_run0_eq : (box12112_20_gram738_right.bind (run row12112Orientation.signs 2 0x61308673)) = box12112_20_gram790_run0 := by decide +kernel

private theorem box12112_20_gram790_run : box12112_20_gram738_right.bind (run row12112Orientation.signs 2 0x61308673) = box12112_20_gram790_run0 :=
  box12112_20_gram790_run0_eq

private def box12112_20_gram790_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram790_run0 0 0 2 8 (-70221029188515) false).map Grid.toRows)
private def box12112_20_gram790_left : Option (Grid 12) := box12112_20_gram790_leftRows.map Grid.ofRows
private theorem box12112_20_gram790_left_eq : splitChild? row12112Orientation.signs box12112_20_gram790_run0 0 0 2 8 (-70221029188515) false = box12112_20_gram790_left := by decide +kernel

private def box12112_20_gram790_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram790_run0 0 0 2 8 (-70221029188515) true).map Grid.toRows)
private def box12112_20_gram790_right : Option (Grid 12) := box12112_20_gram790_rightRows.map Grid.ofRows
private theorem box12112_20_gram790_right_eq : splitChild? row12112Orientation.signs box12112_20_gram790_run0 0 0 2 8 (-70221029188515) true = box12112_20_gram790_right := by decide +kernel

private def box12112_20_gram791_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram790_left.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
private def box12112_20_gram791_run0 : Option (Grid 12) := box12112_20_gram791_run0Rows.map Grid.ofRows
private theorem box12112_20_gram791_run0_eq : (box12112_20_gram790_left.bind (run row12112Orientation.signs 1 0x6582)) = box12112_20_gram791_run0 := by decide +kernel

private theorem box12112_20_gram791_run : box12112_20_gram790_left.bind (run row12112Orientation.signs 1 0x6582) = box12112_20_gram791_run0 :=
  box12112_20_gram791_run0_eq

private def box12112_20_gram791_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram791_run0 0 0 2 3 (56658175845597) false).map Grid.toRows)
private def box12112_20_gram791_left : Option (Grid 12) := box12112_20_gram791_leftRows.map Grid.ofRows
private theorem box12112_20_gram791_left_eq : splitChild? row12112Orientation.signs box12112_20_gram791_run0 0 0 2 3 (56658175845597) false = box12112_20_gram791_left := by decide +kernel

private def box12112_20_gram791_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram791_run0 0 0 2 3 (56658175845597) true).map Grid.toRows)
private def box12112_20_gram791_right : Option (Grid 12) := box12112_20_gram791_rightRows.map Grid.ofRows
private theorem box12112_20_gram791_right_eq : splitChild? row12112Orientation.signs box12112_20_gram791_run0 0 0 2 3 (56658175845597) true = box12112_20_gram791_right := by decide +kernel

private def box12112_20_gram792_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram791_left.bind (run row12112Orientation.signs 1 0x8632))).map Grid.toRows)
private def box12112_20_gram792_run0 : Option (Grid 12) := box12112_20_gram792_run0Rows.map Grid.ofRows
private theorem box12112_20_gram792_run0_eq : (box12112_20_gram791_left.bind (run row12112Orientation.signs 1 0x8632)) = box12112_20_gram792_run0 := by decide +kernel

private theorem box12112_20_gram792_run : box12112_20_gram791_left.bind (run row12112Orientation.signs 1 0x8632) = box12112_20_gram792_run0 :=
  box12112_20_gram792_run0_eq

private def box12112_20_gram792_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram792_run0 0 0 3 6 (88867093120948) false).map Grid.toRows)
private def box12112_20_gram792_left : Option (Grid 12) := box12112_20_gram792_leftRows.map Grid.ofRows
private theorem box12112_20_gram792_left_eq : splitChild? row12112Orientation.signs box12112_20_gram792_run0 0 0 3 6 (88867093120948) false = box12112_20_gram792_left := by decide +kernel

private def box12112_20_gram792_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram792_run0 0 0 3 6 (88867093120948) true).map Grid.toRows)
private def box12112_20_gram792_right : Option (Grid 12) := box12112_20_gram792_rightRows.map Grid.ofRows
private theorem box12112_20_gram792_right_eq : splitChild? row12112Orientation.signs box12112_20_gram792_run0 0 0 3 6 (88867093120948) true = box12112_20_gram792_right := by decide +kernel

private def box12112_20_gram793_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram792_left.bind (run row12112Orientation.signs 8 0x63203286608380628652863265326032))).map Grid.toRows)
private def box12112_20_gram793_run0 : Option (Grid 12) := box12112_20_gram793_run0Rows.map Grid.ofRows
private theorem box12112_20_gram793_run0_eq : (box12112_20_gram792_left.bind (run row12112Orientation.signs 8 0x63203286608380628652863265326032)) = box12112_20_gram793_run0 := by decide +kernel

private theorem box12112_20_gram793_run : box12112_20_gram792_left.bind (run row12112Orientation.signs 8 0x63203286608380628652863265326032) = box12112_20_gram793_run0 :=
  box12112_20_gram793_run0_eq

def box12112_20_gram793 : Tree 12 := .close 8 0x63203286608380628652863265326032
private theorem box12112_20_gram793_checked : box12112_20_gram793.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram792_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram793_run (by decide +kernel)

private def box12112_20_gram794_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram792_right.bind (run row12112Orientation.signs 7 0x3287728372637285768375636532))).map Grid.toRows)
private def box12112_20_gram794_run0 : Option (Grid 12) := box12112_20_gram794_run0Rows.map Grid.ofRows
private theorem box12112_20_gram794_run0_eq : (box12112_20_gram792_right.bind (run row12112Orientation.signs 7 0x3287728372637285768375636532)) = box12112_20_gram794_run0 := by decide +kernel

private theorem box12112_20_gram794_run : box12112_20_gram792_right.bind (run row12112Orientation.signs 7 0x3287728372637285768375636532) = box12112_20_gram794_run0 :=
  box12112_20_gram794_run0_eq

def box12112_20_gram794 : Tree 12 := .close 7 0x3287728372637285768375636532
private theorem box12112_20_gram794_checked : box12112_20_gram794.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram792_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram794_run (by decide +kernel)

def box12112_20_gram792 : Tree 12 := .split 1 0x8632 3 6 (88867093120948) box12112_20_gram793 box12112_20_gram794
private theorem box12112_20_gram792_checked : box12112_20_gram792.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram791_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram792_run box12112_20_gram792_left_eq box12112_20_gram792_right_eq box12112_20_gram793_checked box12112_20_gram794_checked

private def box12112_20_gram795_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram791_right.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_20_gram795_run0 : Option (Grid 12) := box12112_20_gram795_run0Rows.map Grid.ofRows
private theorem box12112_20_gram795_run0_eq : (box12112_20_gram791_right.bind (run row12112Orientation.signs 1 0x2130)) = box12112_20_gram795_run0 := by decide +kernel

private theorem box12112_20_gram795_run : box12112_20_gram791_right.bind (run row12112Orientation.signs 1 0x2130) = box12112_20_gram795_run0 :=
  box12112_20_gram795_run0_eq

private def box12112_20_gram795_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram795_run0 0 0 3 6 (88867093120948) false).map Grid.toRows)
private def box12112_20_gram795_left : Option (Grid 12) := box12112_20_gram795_leftRows.map Grid.ofRows
private theorem box12112_20_gram795_left_eq : splitChild? row12112Orientation.signs box12112_20_gram795_run0 0 0 3 6 (88867093120948) false = box12112_20_gram795_left := by decide +kernel

private def box12112_20_gram795_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram795_run0 0 0 3 6 (88867093120948) true).map Grid.toRows)
private def box12112_20_gram795_right : Option (Grid 12) := box12112_20_gram795_rightRows.map Grid.ofRows
private theorem box12112_20_gram795_right_eq : splitChild? row12112Orientation.signs box12112_20_gram795_run0 0 0 3 6 (88867093120948) true = box12112_20_gram795_right := by decide +kernel

private def box12112_20_gram796_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram795_left.bind (run row12112Orientation.signs 10 0x9062927172857563726376835162653261326032))).map Grid.toRows)
private def box12112_20_gram796_run0 : Option (Grid 12) := box12112_20_gram796_run0Rows.map Grid.ofRows
private theorem box12112_20_gram796_run0_eq : (box12112_20_gram795_left.bind (run row12112Orientation.signs 10 0x9062927172857563726376835162653261326032)) = box12112_20_gram796_run0 := by decide +kernel

private theorem box12112_20_gram796_run : box12112_20_gram795_left.bind (run row12112Orientation.signs 10 0x9062927172857563726376835162653261326032) = box12112_20_gram796_run0 :=
  box12112_20_gram796_run0_eq

private def box12112_20_gram796_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram796_run0 0 0 2 8 (-93128684350647) false).map Grid.toRows)
private def box12112_20_gram796_left : Option (Grid 12) := box12112_20_gram796_leftRows.map Grid.ofRows
private theorem box12112_20_gram796_left_eq : splitChild? row12112Orientation.signs box12112_20_gram796_run0 0 0 2 8 (-93128684350647) false = box12112_20_gram796_left := by decide +kernel

private def box12112_20_gram796_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram796_run0 0 0 2 8 (-93128684350647) true).map Grid.toRows)
private def box12112_20_gram796_right : Option (Grid 12) := box12112_20_gram796_rightRows.map Grid.ofRows
private theorem box12112_20_gram796_right_eq : splitChild? row12112Orientation.signs box12112_20_gram796_run0 0 0 2 8 (-93128684350647) true = box12112_20_gram796_right := by decide +kernel

private def box12112_20_gram797_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram796_left.bind (run row12112Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12112_20_gram797_run0 : Option (Grid 12) := box12112_20_gram797_run0Rows.map Grid.ofRows
private theorem box12112_20_gram797_run0_eq : (box12112_20_gram796_left.bind (run row12112Orientation.signs 1 0x7285)) = box12112_20_gram797_run0 := by decide +kernel

private theorem box12112_20_gram797_run : box12112_20_gram796_left.bind (run row12112Orientation.signs 1 0x7285) = box12112_20_gram797_run0 :=
  box12112_20_gram797_run0_eq

private def box12112_20_gram797_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram797_run0 0 0 2 3 (72784404336270) false).map Grid.toRows)
private def box12112_20_gram797_left : Option (Grid 12) := box12112_20_gram797_leftRows.map Grid.ofRows
private theorem box12112_20_gram797_left_eq : splitChild? row12112Orientation.signs box12112_20_gram797_run0 0 0 2 3 (72784404336270) false = box12112_20_gram797_left := by decide +kernel

private def box12112_20_gram797_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram797_run0 0 0 2 3 (72784404336270) true).map Grid.toRows)
private def box12112_20_gram797_right : Option (Grid 12) := box12112_20_gram797_rightRows.map Grid.ofRows
private theorem box12112_20_gram797_right_eq : splitChild? row12112Orientation.signs box12112_20_gram797_run0 0 0 2 3 (72784404336270) true = box12112_20_gram797_right := by decide +kernel

private def box12112_20_gram798_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram797_left.bind (run row12112Orientation.signs 29 0xb1a5a194b5636382b372b17291625186718361838673b26381636182b3727632653281329271b1607283b2637263b06353828652815251322130))).map Grid.toRows)
private def box12112_20_gram798_run0 : Option (Grid 12) := box12112_20_gram798_run0Rows.map Grid.ofRows
private theorem box12112_20_gram798_run0_eq : (box12112_20_gram797_left.bind (run row12112Orientation.signs 29 0xb1a5a194b5636382b372b17291625186718361838673b26381636182b3727632653281329271b1607283b2637263b06353828652815251322130)) = box12112_20_gram798_run0 := by decide +kernel

private theorem box12112_20_gram798_run : box12112_20_gram797_left.bind (run row12112Orientation.signs 29 0xb1a5a194b5636382b372b17291625186718361838673b26381636182b3727632653281329271b1607283b2637263b06353828652815251322130) = box12112_20_gram798_run0 :=
  box12112_20_gram798_run0_eq

def box12112_20_gram798 : Tree 12 := .close 29 0xb1a5a194b5636382b372b17291625186718361838673b26381636182b3727632653281329271b1607283b2637263b06353828652815251322130
private theorem box12112_20_gram798_checked : box12112_20_gram798.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram797_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram798_run (by decide +kernel)

private def box12112_20_gram799_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram797_right.bind (run row12112Orientation.signs 5 0xb160b063603292712130))).map Grid.toRows)
private def box12112_20_gram799_run0 : Option (Grid 12) := box12112_20_gram799_run0Rows.map Grid.ofRows
private theorem box12112_20_gram799_run0_eq : (box12112_20_gram797_right.bind (run row12112Orientation.signs 5 0xb160b063603292712130)) = box12112_20_gram799_run0 := by decide +kernel

private theorem box12112_20_gram799_run : box12112_20_gram797_right.bind (run row12112Orientation.signs 5 0xb160b063603292712130) = box12112_20_gram799_run0 :=
  box12112_20_gram799_run0_eq

private def box12112_20_gram799_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram799_run0 0 0 3 6 (76987106416912) false).map Grid.toRows)
private def box12112_20_gram799_left : Option (Grid 12) := box12112_20_gram799_leftRows.map Grid.ofRows
private theorem box12112_20_gram799_left_eq : splitChild? row12112Orientation.signs box12112_20_gram799_run0 0 0 3 6 (76987106416912) false = box12112_20_gram799_left := by decide +kernel

private def box12112_20_gram799_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram799_run0 0 0 3 6 (76987106416912) true).map Grid.toRows)
private def box12112_20_gram799_right : Option (Grid 12) := box12112_20_gram799_rightRows.map Grid.ofRows
private theorem box12112_20_gram799_right_eq : splitChild? row12112Orientation.signs box12112_20_gram799_run0 0 0 3 6 (76987106416912) true = box12112_20_gram799_right := by decide +kernel

private def box12112_20_gram800_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram799_left.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b3724391b26393629271728575637263a1947683916265326132))).map Grid.toRows)
private def box12112_20_gram800_run0 : Option (Grid 12) := box12112_20_gram800_run0Rows.map Grid.ofRows
private theorem box12112_20_gram800_run0_eq : (box12112_20_gram799_left.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b3724391b26393629271728575637263a1947683916265326132)) = box12112_20_gram800_run0 := by decide +kernel

private theorem box12112_20_gram800_run : box12112_20_gram799_left.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b3724391b26393629271728575637263a1947683916265326132) = box12112_20_gram800_run0 :=
  box12112_20_gram800_run0_eq

private def box12112_20_gram800_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram800_run0 0 0 2 8 (-104582511931713) false).map Grid.toRows)
private def box12112_20_gram800_left : Option (Grid 12) := box12112_20_gram800_leftRows.map Grid.ofRows
private theorem box12112_20_gram800_left_eq : splitChild? row12112Orientation.signs box12112_20_gram800_run0 0 0 2 8 (-104582511931713) false = box12112_20_gram800_left := by decide +kernel

private def box12112_20_gram800_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram800_run0 0 0 2 8 (-104582511931713) true).map Grid.toRows)
private def box12112_20_gram800_right : Option (Grid 12) := box12112_20_gram800_rightRows.map Grid.ofRows
private theorem box12112_20_gram800_right_eq : splitChild? row12112Orientation.signs box12112_20_gram800_run0 0 0 2 8 (-104582511931713) true = box12112_20_gram800_right := by decide +kernel

private theorem box12112_20_gram801_run : box12112_20_gram800_left.bind (run row12112Orientation.signs 0 0x0) = box12112_20_gram800_left :=
  run_from_zero row12112Orientation.signs 0 box12112_20_gram800_left

private def box12112_20_gram801_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram800_left 0 0 2 3 (80847518581607) false).map Grid.toRows)
private def box12112_20_gram801_left : Option (Grid 12) := box12112_20_gram801_leftRows.map Grid.ofRows
private theorem box12112_20_gram801_left_eq : splitChild? row12112Orientation.signs box12112_20_gram800_left 0 0 2 3 (80847518581607) false = box12112_20_gram801_left := by decide +kernel

private def box12112_20_gram801_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram800_left 0 0 2 3 (80847518581607) true).map Grid.toRows)
private def box12112_20_gram801_right : Option (Grid 12) := box12112_20_gram801_rightRows.map Grid.ofRows
private theorem box12112_20_gram801_right_eq : splitChild? row12112Orientation.signs box12112_20_gram800_left 0 0 2 3 (80847518581607) true = box12112_20_gram801_right := by decide +kernel

private def box12112_20_gram802_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram801_left.bind (run row12112Orientation.signs 11 0xb1a5b563b372b1726532713251327283b2635382b372))).map Grid.toRows)
private def box12112_20_gram802_run0 : Option (Grid 12) := box12112_20_gram802_run0Rows.map Grid.ofRows
private theorem box12112_20_gram802_run0_eq : (box12112_20_gram801_left.bind (run row12112Orientation.signs 11 0xb1a5b563b372b1726532713251327283b2635382b372)) = box12112_20_gram802_run0 := by decide +kernel

private theorem box12112_20_gram802_run : box12112_20_gram801_left.bind (run row12112Orientation.signs 11 0xb1a5b563b372b1726532713251327283b2635382b372) = box12112_20_gram802_run0 :=
  box12112_20_gram802_run0_eq

def box12112_20_gram802 : Tree 12 := .close 11 0xb1a5b563b372b1726532713251327283b2635382b372
private theorem box12112_20_gram802_checked : box12112_20_gram802.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram801_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram802_run (by decide +kernel)

private def box12112_20_gram803_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram801_right.bind (run row12112Orientation.signs 24 0xb241b4214296b263b372b172b43243216430423042107285b263b3724031752143214210728572834253513260322130))).map Grid.toRows)
private def box12112_20_gram803_run0 : Option (Grid 12) := box12112_20_gram803_run0Rows.map Grid.ofRows
private theorem box12112_20_gram803_run0_eq : (box12112_20_gram801_right.bind (run row12112Orientation.signs 24 0xb241b4214296b263b372b172b43243216430423042107285b263b3724031752143214210728572834253513260322130)) = box12112_20_gram803_run0 := by decide +kernel

private theorem box12112_20_gram803_run : box12112_20_gram801_right.bind (run row12112Orientation.signs 24 0xb241b4214296b263b372b172b43243216430423042107285b263b3724031752143214210728572834253513260322130) = box12112_20_gram803_run0 :=
  box12112_20_gram803_run0_eq

def box12112_20_gram803 : Tree 12 := .close 24 0xb241b4214296b263b372b172b43243216430423042107285b263b3724031752143214210728572834253513260322130
private theorem box12112_20_gram803_checked : box12112_20_gram803.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram801_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram803_run (by decide +kernel)

def box12112_20_gram801 : Tree 12 := .split 0 0x0 2 3 (80847518581607) box12112_20_gram802 box12112_20_gram803
private theorem box12112_20_gram801_checked : box12112_20_gram801.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram800_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram801_run box12112_20_gram801_left_eq box12112_20_gram801_right_eq box12112_20_gram802_checked box12112_20_gram803_checked

private def box12112_20_gram804_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram800_right.bind (run row12112Orientation.signs 16 0x321021b7b1a5b563b2636382b37286526532713251327283b26365825382b372))).map Grid.toRows)
private def box12112_20_gram804_run0 : Option (Grid 12) := box12112_20_gram804_run0Rows.map Grid.ofRows
private theorem box12112_20_gram804_run0_eq : (box12112_20_gram800_right.bind (run row12112Orientation.signs 16 0x321021b7b1a5b563b2636382b37286526532713251327283b26365825382b372)) = box12112_20_gram804_run0 := by decide +kernel

private theorem box12112_20_gram804_run : box12112_20_gram800_right.bind (run row12112Orientation.signs 16 0x321021b7b1a5b563b2636382b37286526532713251327283b26365825382b372) = box12112_20_gram804_run0 :=
  box12112_20_gram804_run0_eq

def box12112_20_gram804 : Tree 12 := .close 16 0x321021b7b1a5b563b2636382b37286526532713251327283b26365825382b372
private theorem box12112_20_gram804_checked : box12112_20_gram804.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram800_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram804_run (by decide +kernel)

def box12112_20_gram800 : Tree 12 := .split 18 0xb263b372b263b372b263b3724391b26393629271728575637263a1947683916265326132 2 8 (-104582511931713) box12112_20_gram801 box12112_20_gram804
private theorem box12112_20_gram800_checked : box12112_20_gram800.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram799_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram800_run box12112_20_gram800_left_eq box12112_20_gram800_right_eq box12112_20_gram801_checked box12112_20_gram804_checked

private def box12112_20_gram805_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram799_right.bind (run row12112Orientation.signs 32 0xb172b142b241b42142304296b1a46453b172b43240314321421054ba4296b563b263b372b4324031432164304210b263b372403143214210b263b37243914031b263b37293624391927172857563b26372639362a19476839162653261326032))).map Grid.toRows)
private def box12112_20_gram805_run0 : Option (Grid 12) := box12112_20_gram805_run0Rows.map Grid.ofRows
private theorem box12112_20_gram805_run0_eq : (box12112_20_gram799_right.bind (run row12112Orientation.signs 32 0xb172b142b241b42142304296b1a46453b172b43240314321421054ba4296b563b263b372b4324031432164304210b263b372403143214210b263b37243914031b263b37293624391927172857563b26372639362a19476839162653261326032)) = box12112_20_gram805_run0 := by decide +kernel

private def box12112_20_gram805_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram805_run0.bind (run row12112Orientation.signs 16 0xb172b142b241b42142304296b1a46453b172b43240314321421054ba4296b563))).map Grid.toRows)
private def box12112_20_gram805_run32 : Option (Grid 12) := box12112_20_gram805_run32Rows.map Grid.ofRows
private theorem box12112_20_gram805_run32_eq : (box12112_20_gram805_run0.bind (run row12112Orientation.signs 16 0xb172b142b241b42142304296b1a46453b172b43240314321421054ba4296b563)) = box12112_20_gram805_run32 := by decide +kernel

private theorem box12112_20_gram805_run : box12112_20_gram799_right.bind (run row12112Orientation.signs 48 0xb172b142b241b42142304296b1a46453b172b43240314321421054ba4296b563b263b372b4324031432164304210b263b372403143214210b263b37243914031b263b37293624391927172857563b26372639362a19476839162653261326032) = box12112_20_gram805_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0xb172b142b241b42142304296b1a46453b172b43240314321421054ba4296b563b263b372b4324031432164304210b263b372403143214210b263b37243914031b263b37293624391927172857563b26372639362a19476839162653261326032 box12112_20_gram805_run0_eq (box12112_20_gram805_run32_eq)

def box12112_20_gram805 : Tree 12 := .close 48 0xb172b142b241b42142304296b1a46453b172b43240314321421054ba4296b563b263b372b4324031432164304210b263b372403143214210b263b37243914031b263b37293624391927172857563b26372639362a19476839162653261326032
private theorem box12112_20_gram805_checked : box12112_20_gram805.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram799_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram805_run (by decide +kernel)

def box12112_20_gram799 : Tree 12 := .split 5 0xb160b063603292712130 3 6 (76987106416912) box12112_20_gram800 box12112_20_gram805
private theorem box12112_20_gram799_checked : box12112_20_gram799.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram797_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram799_run box12112_20_gram799_left_eq box12112_20_gram799_right_eq box12112_20_gram800_checked box12112_20_gram805_checked

def box12112_20_gram797 : Tree 12 := .split 1 0x7285 2 3 (72784404336270) box12112_20_gram798 box12112_20_gram799
private theorem box12112_20_gram797_checked : box12112_20_gram797.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram796_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram797_run box12112_20_gram797_left_eq box12112_20_gram797_right_eq box12112_20_gram798_checked box12112_20_gram799_checked

private def box12112_20_gram806_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram796_right.bind (run row12112Orientation.signs 8 0x97109086708370636082806286528632))).map Grid.toRows)
private def box12112_20_gram806_run0 : Option (Grid 12) := box12112_20_gram806_run0Rows.map Grid.ofRows
private theorem box12112_20_gram806_run0_eq : (box12112_20_gram796_right.bind (run row12112Orientation.signs 8 0x97109086708370636082806286528632)) = box12112_20_gram806_run0 := by decide +kernel

private theorem box12112_20_gram806_run : box12112_20_gram796_right.bind (run row12112Orientation.signs 8 0x97109086708370636082806286528632) = box12112_20_gram806_run0 :=
  box12112_20_gram806_run0_eq

def box12112_20_gram806 : Tree 12 := .close 8 0x97109086708370636082806286528632
private theorem box12112_20_gram806_checked : box12112_20_gram806.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram796_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram806_run (by decide +kernel)

def box12112_20_gram796 : Tree 12 := .split 10 0x9062927172857563726376835162653261326032 2 8 (-93128684350647) box12112_20_gram797 box12112_20_gram806
private theorem box12112_20_gram796_checked : box12112_20_gram796.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram795_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram796_run box12112_20_gram796_left_eq box12112_20_gram796_right_eq box12112_20_gram797_checked box12112_20_gram806_checked

private def box12112_20_gram807_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram795_right.bind (run row12112Orientation.signs 9 0xb12051207683b06350638652653261326032))).map Grid.toRows)
private def box12112_20_gram807_run0 : Option (Grid 12) := box12112_20_gram807_run0Rows.map Grid.ofRows
private theorem box12112_20_gram807_run0_eq : (box12112_20_gram795_right.bind (run row12112Orientation.signs 9 0xb12051207683b06350638652653261326032)) = box12112_20_gram807_run0 := by decide +kernel

private theorem box12112_20_gram807_run : box12112_20_gram795_right.bind (run row12112Orientation.signs 9 0xb12051207683b06350638652653261326032) = box12112_20_gram807_run0 :=
  box12112_20_gram807_run0_eq

private def box12112_20_gram807_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram807_run0 0 0 2 8 (-93128684350647) false).map Grid.toRows)
private def box12112_20_gram807_left : Option (Grid 12) := box12112_20_gram807_leftRows.map Grid.ofRows
private theorem box12112_20_gram807_left_eq : splitChild? row12112Orientation.signs box12112_20_gram807_run0 0 0 2 8 (-93128684350647) false = box12112_20_gram807_left := by decide +kernel

private def box12112_20_gram807_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram807_run0 0 0 2 8 (-93128684350647) true).map Grid.toRows)
private def box12112_20_gram807_right : Option (Grid 12) := box12112_20_gram807_rightRows.map Grid.ofRows
private theorem box12112_20_gram807_right_eq : splitChild? row12112Orientation.signs box12112_20_gram807_run0 0 0 2 8 (-93128684350647) true = box12112_20_gram807_right := by decide +kernel

private theorem box12112_20_gram808_run : box12112_20_gram807_left.bind (run row12112Orientation.signs 0 0x0) = box12112_20_gram807_left :=
  run_from_zero row12112Orientation.signs 0 box12112_20_gram807_left

private def box12112_20_gram808_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram807_left 0 0 2 3 (72784404336270) false).map Grid.toRows)
private def box12112_20_gram808_left : Option (Grid 12) := box12112_20_gram808_leftRows.map Grid.ofRows
private theorem box12112_20_gram808_left_eq : splitChild? row12112Orientation.signs box12112_20_gram807_left 0 0 2 3 (72784404336270) false = box12112_20_gram808_left := by decide +kernel

private def box12112_20_gram808_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram807_left 0 0 2 3 (72784404336270) true).map Grid.toRows)
private def box12112_20_gram808_right : Option (Grid 12) := box12112_20_gram808_rightRows.map Grid.ofRows
private theorem box12112_20_gram808_right_eq : splitChild? row12112Orientation.signs box12112_20_gram807_left 0 0 2 3 (72784404336270) true = box12112_20_gram808_right := by decide +kernel

private def box12112_20_gram809_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram808_left.bind (run row12112Orientation.signs 7 0x2183816281528632613251322130))).map Grid.toRows)
private def box12112_20_gram809_run0 : Option (Grid 12) := box12112_20_gram809_run0Rows.map Grid.ofRows
private theorem box12112_20_gram809_run0_eq : (box12112_20_gram808_left.bind (run row12112Orientation.signs 7 0x2183816281528632613251322130)) = box12112_20_gram809_run0 := by decide +kernel

private theorem box12112_20_gram809_run : box12112_20_gram808_left.bind (run row12112Orientation.signs 7 0x2183816281528632613251322130) = box12112_20_gram809_run0 :=
  box12112_20_gram809_run0_eq

def box12112_20_gram809 : Tree 12 := .close 7 0x2183816281528632613251322130
private theorem box12112_20_gram809_checked : box12112_20_gram809.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram808_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram809_run (by decide +kernel)

private def box12112_20_gram810_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram808_right.bind (run row12112Orientation.signs 22 0xb263b372b362b263b372b263b372b362b263b3727285b263b37292717521421072857563b263726351322130))).map Grid.toRows)
private def box12112_20_gram810_run0 : Option (Grid 12) := box12112_20_gram810_run0Rows.map Grid.ofRows
private theorem box12112_20_gram810_run0_eq : (box12112_20_gram808_right.bind (run row12112Orientation.signs 22 0xb263b372b362b263b372b263b372b362b263b3727285b263b37292717521421072857563b263726351322130)) = box12112_20_gram810_run0 := by decide +kernel

private theorem box12112_20_gram810_run : box12112_20_gram808_right.bind (run row12112Orientation.signs 22 0xb263b372b362b263b372b263b372b362b263b3727285b263b37292717521421072857563b263726351322130) = box12112_20_gram810_run0 :=
  box12112_20_gram810_run0_eq

private def box12112_20_gram810_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram810_run0 0 0 3 6 (100747079824984) false).map Grid.toRows)
private def box12112_20_gram810_left : Option (Grid 12) := box12112_20_gram810_leftRows.map Grid.ofRows
private theorem box12112_20_gram810_left_eq : splitChild? row12112Orientation.signs box12112_20_gram810_run0 0 0 3 6 (100747079824984) false = box12112_20_gram810_left := by decide +kernel

private def box12112_20_gram810_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram810_run0 0 0 3 6 (100747079824984) true).map Grid.toRows)
private def box12112_20_gram810_right : Option (Grid 12) := box12112_20_gram810_rightRows.map Grid.ofRows
private theorem box12112_20_gram810_right_eq : splitChild? row12112Orientation.signs box12112_20_gram810_run0 0 0 3 6 (100747079824984) true = box12112_20_gram810_right := by decide +kernel

private def box12112_20_gram811_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram810_left.bind (run row12112Orientation.signs 32 0xb241b4214296b263b372b172b362b432b13264514251432154ba4296b563b263b372b362b4324321643042104031432172857563b2637263b37243917683b2637263b372b36293629162653261326032))).map Grid.toRows)
private def box12112_20_gram811_run0 : Option (Grid 12) := box12112_20_gram811_run0Rows.map Grid.ofRows
private theorem box12112_20_gram811_run0_eq : (box12112_20_gram810_left.bind (run row12112Orientation.signs 32 0xb241b4214296b263b372b172b362b432b13264514251432154ba4296b563b263b372b362b4324321643042104031432172857563b2637263b37243917683b2637263b372b36293629162653261326032)) = box12112_20_gram811_run0 := by decide +kernel

private def box12112_20_gram811_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram811_run0.bind (run row12112Orientation.signs 8 0xb241b4214296b263b372b172b362b432))).map Grid.toRows)
private def box12112_20_gram811_run32 : Option (Grid 12) := box12112_20_gram811_run32Rows.map Grid.ofRows
private theorem box12112_20_gram811_run32_eq : (box12112_20_gram811_run0.bind (run row12112Orientation.signs 8 0xb241b4214296b263b372b172b362b432)) = box12112_20_gram811_run32 := by decide +kernel

private theorem box12112_20_gram811_run : box12112_20_gram810_left.bind (run row12112Orientation.signs 40 0xb241b4214296b263b372b172b362b432b13264514251432154ba4296b563b263b372b362b4324321643042104031432172857563b2637263b37243917683b2637263b372b36293629162653261326032) = box12112_20_gram811_run32 :=
  run_from_eq row12112Orientation.signs 32 8 0xb241b4214296b263b372b172b362b432b13264514251432154ba4296b563b263b372b362b4324321643042104031432172857563b2637263b37243917683b2637263b372b36293629162653261326032 box12112_20_gram811_run0_eq (box12112_20_gram811_run32_eq)

def box12112_20_gram811 : Tree 12 := .close 40 0xb241b4214296b263b372b172b362b432b13264514251432154ba4296b563b263b372b362b4324321643042104031432172857563b2637263b37243917683b2637263b372b36293629162653261326032
private theorem box12112_20_gram811_checked : box12112_20_gram811.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram810_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram811_run (by decide +kernel)

private def box12112_20_gram812_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram810_right.bind (run row12112Orientation.signs 32 0xb1a4a194b453b582b372b172a1524321421054baa2b8a8b572b3b873b563b263b582b372b362b43240314321b873b2637263b372b3624391728576837563b2637263b372b3629362916265326132))).map Grid.toRows)
private def box12112_20_gram812_run0 : Option (Grid 12) := box12112_20_gram812_run0Rows.map Grid.ofRows
private theorem box12112_20_gram812_run0_eq : (box12112_20_gram810_right.bind (run row12112Orientation.signs 32 0xb1a4a194b453b582b372b172a1524321421054baa2b8a8b572b3b873b563b263b582b372b362b43240314321b873b2637263b372b3624391728576837563b2637263b372b3629362916265326132)) = box12112_20_gram812_run0 := by decide +kernel

private def box12112_20_gram812_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram812_run0.bind (run row12112Orientation.signs 7 0xb1a4a194b453b582b372b172a152))).map Grid.toRows)
private def box12112_20_gram812_run32 : Option (Grid 12) := box12112_20_gram812_run32Rows.map Grid.ofRows
private theorem box12112_20_gram812_run32_eq : (box12112_20_gram812_run0.bind (run row12112Orientation.signs 7 0xb1a4a194b453b582b372b172a152)) = box12112_20_gram812_run32 := by decide +kernel

private theorem box12112_20_gram812_run : box12112_20_gram810_right.bind (run row12112Orientation.signs 39 0xb1a4a194b453b582b372b172a1524321421054baa2b8a8b572b3b873b563b263b582b372b362b43240314321b873b2637263b372b3624391728576837563b2637263b372b3629362916265326132) = box12112_20_gram812_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0xb1a4a194b453b582b372b172a1524321421054baa2b8a8b572b3b873b563b263b582b372b362b43240314321b873b2637263b372b3624391728576837563b2637263b372b3629362916265326132 box12112_20_gram812_run0_eq (box12112_20_gram812_run32_eq)

def box12112_20_gram812 : Tree 12 := .close 39 0xb1a4a194b453b582b372b172a1524321421054baa2b8a8b572b3b873b563b263b582b372b362b43240314321b873b2637263b372b3624391728576837563b2637263b372b3629362916265326132
private theorem box12112_20_gram812_checked : box12112_20_gram812.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram810_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram812_run (by decide +kernel)

def box12112_20_gram810 : Tree 12 := .split 22 0xb263b372b362b263b372b263b372b362b263b3727285b263b37292717521421072857563b263726351322130 3 6 (100747079824984) box12112_20_gram811 box12112_20_gram812
private theorem box12112_20_gram810_checked : box12112_20_gram810.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram808_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram810_run box12112_20_gram810_left_eq box12112_20_gram810_right_eq box12112_20_gram811_checked box12112_20_gram812_checked

def box12112_20_gram808 : Tree 12 := .split 0 0x0 2 3 (72784404336270) box12112_20_gram809 box12112_20_gram810
private theorem box12112_20_gram808_checked : box12112_20_gram808.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram807_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram808_run box12112_20_gram808_left_eq box12112_20_gram808_right_eq box12112_20_gram809_checked box12112_20_gram810_checked

private def box12112_20_gram813_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram807_right.bind (run row12112Orientation.signs 4 0x2183816286328620))).map Grid.toRows)
private def box12112_20_gram813_run0 : Option (Grid 12) := box12112_20_gram813_run0Rows.map Grid.ofRows
private theorem box12112_20_gram813_run0_eq : (box12112_20_gram807_right.bind (run row12112Orientation.signs 4 0x2183816286328620)) = box12112_20_gram813_run0 := by decide +kernel

private theorem box12112_20_gram813_run : box12112_20_gram807_right.bind (run row12112Orientation.signs 4 0x2183816286328620) = box12112_20_gram813_run0 :=
  box12112_20_gram813_run0_eq

def box12112_20_gram813 : Tree 12 := .close 4 0x2183816286328620
private theorem box12112_20_gram813_checked : box12112_20_gram813.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram807_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram813_run (by decide +kernel)

def box12112_20_gram807 : Tree 12 := .split 9 0xb12051207683b06350638652653261326032 2 8 (-93128684350647) box12112_20_gram808 box12112_20_gram813
private theorem box12112_20_gram807_checked : box12112_20_gram807.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram795_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram807_run box12112_20_gram807_left_eq box12112_20_gram807_right_eq box12112_20_gram808_checked box12112_20_gram813_checked

def box12112_20_gram795 : Tree 12 := .split 1 0x2130 3 6 (88867093120948) box12112_20_gram796 box12112_20_gram807
private theorem box12112_20_gram795_checked : box12112_20_gram795.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram791_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram795_run box12112_20_gram795_left_eq box12112_20_gram795_right_eq box12112_20_gram796_checked box12112_20_gram807_checked

def box12112_20_gram791 : Tree 12 := .split 1 0x6582 2 3 (56658175845597) box12112_20_gram792 box12112_20_gram795
private theorem box12112_20_gram791_checked : box12112_20_gram791.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram790_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram791_run box12112_20_gram791_left_eq box12112_20_gram791_right_eq box12112_20_gram792_checked box12112_20_gram795_checked

private theorem box12112_20_gram814_run : box12112_20_gram790_right.bind (run row12112Orientation.signs 0 0x0) = box12112_20_gram790_right :=
  run_from_zero row12112Orientation.signs 0 box12112_20_gram790_right

private def box12112_20_gram814_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram790_right 0 0 2 3 (56658175845597) false).map Grid.toRows)
private def box12112_20_gram814_left : Option (Grid 12) := box12112_20_gram814_leftRows.map Grid.ofRows
private theorem box12112_20_gram814_left_eq : splitChild? row12112Orientation.signs box12112_20_gram790_right 0 0 2 3 (56658175845597) false = box12112_20_gram814_left := by decide +kernel

private def box12112_20_gram814_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram790_right 0 0 2 3 (56658175845597) true).map Grid.toRows)
private def box12112_20_gram814_right : Option (Grid 12) := box12112_20_gram814_rightRows.map Grid.ofRows
private theorem box12112_20_gram814_right_eq : splitChild? row12112Orientation.signs box12112_20_gram790_right 0 0 2 3 (56658175845597) true = box12112_20_gram814_right := by decide +kernel

private def box12112_20_gram815_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram814_left.bind (run row12112Orientation.signs 8 0x60526532658250628620658260826032))).map Grid.toRows)
private def box12112_20_gram815_run0 : Option (Grid 12) := box12112_20_gram815_run0Rows.map Grid.ofRows
private theorem box12112_20_gram815_run0_eq : (box12112_20_gram814_left.bind (run row12112Orientation.signs 8 0x60526532658250628620658260826032)) = box12112_20_gram815_run0 := by decide +kernel

private theorem box12112_20_gram815_run : box12112_20_gram814_left.bind (run row12112Orientation.signs 8 0x60526532658250628620658260826032) = box12112_20_gram815_run0 :=
  box12112_20_gram815_run0_eq

def box12112_20_gram815 : Tree 12 := .close 8 0x60526532658250628620658260826032
private theorem box12112_20_gram815_checked : box12112_20_gram815.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram814_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram815_run (by decide +kernel)

private def box12112_20_gram816_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram814_right.bind (run row12112Orientation.signs 8 0x10838163618280628132613260322130))).map Grid.toRows)
private def box12112_20_gram816_run0 : Option (Grid 12) := box12112_20_gram816_run0Rows.map Grid.ofRows
private theorem box12112_20_gram816_run0_eq : (box12112_20_gram814_right.bind (run row12112Orientation.signs 8 0x10838163618280628132613260322130)) = box12112_20_gram816_run0 := by decide +kernel

private theorem box12112_20_gram816_run : box12112_20_gram814_right.bind (run row12112Orientation.signs 8 0x10838163618280628132613260322130) = box12112_20_gram816_run0 :=
  box12112_20_gram816_run0_eq

def box12112_20_gram816 : Tree 12 := .close 8 0x10838163618280628132613260322130
private theorem box12112_20_gram816_checked : box12112_20_gram816.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram814_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram816_run (by decide +kernel)

def box12112_20_gram814 : Tree 12 := .split 0 0x0 2 3 (56658175845597) box12112_20_gram815 box12112_20_gram816
private theorem box12112_20_gram814_checked : box12112_20_gram814.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram790_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram814_run box12112_20_gram814_left_eq box12112_20_gram814_right_eq box12112_20_gram815_checked box12112_20_gram816_checked

def box12112_20_gram790 : Tree 12 := .split 2 0x61308673 2 8 (-70221029188515) box12112_20_gram791 box12112_20_gram814
theorem box12112_20_gram790_checked : box12112_20_gram790.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram738_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram790_run box12112_20_gram790_left_eq box12112_20_gram790_right_eq box12112_20_gram791_checked box12112_20_gram814_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
