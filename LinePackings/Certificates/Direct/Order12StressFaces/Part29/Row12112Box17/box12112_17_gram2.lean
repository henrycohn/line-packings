module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box17.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box17.Bounds

/-! # Gram checks for row 12112 on coherence interval 17

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_17_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram1_left.bind (run row12112Orientation.signs 4 0x3260213060323260))).map Grid.toRows)
private def box12112_17_gram2_run0 : Option (Grid 12) := box12112_17_gram2_run0Rows.map Grid.ofRows
private theorem box12112_17_gram2_run0_eq : (box12112_17_gram1_left.bind (run row12112Orientation.signs 4 0x3260213060323260)) = box12112_17_gram2_run0 := by decide +kernel

private theorem box12112_17_gram2_run : box12112_17_gram1_left.bind (run row12112Orientation.signs 4 0x3260213060323260) = box12112_17_gram2_run0 :=
  box12112_17_gram2_run0_eq

private def box12112_17_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram2_run0 0 0 2 8 (-114908602141593) false).map Grid.toRows)
private def box12112_17_gram2_left : Option (Grid 12) := box12112_17_gram2_leftRows.map Grid.ofRows
private theorem box12112_17_gram2_left_eq : splitChild? row12112Orientation.signs box12112_17_gram2_run0 0 0 2 8 (-114908602141593) false = box12112_17_gram2_left := by decide +kernel

private def box12112_17_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram2_run0 0 0 2 8 (-114908602141593) true).map Grid.toRows)
private def box12112_17_gram2_right : Option (Grid 12) := box12112_17_gram2_rightRows.map Grid.ofRows
private theorem box12112_17_gram2_right_eq : splitChild? row12112Orientation.signs box12112_17_gram2_run0 0 0 2 8 (-114908602141593) true = box12112_17_gram2_right := by decide +kernel

private def box12112_17_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram2_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_17_gram3_run0 : Option (Grid 12) := box12112_17_gram3_run0Rows.map Grid.ofRows
private theorem box12112_17_gram3_run0_eq : (box12112_17_gram2_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_17_gram3_run0 := by decide +kernel

private theorem box12112_17_gram3_run : box12112_17_gram2_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_17_gram3_run0 :=
  box12112_17_gram3_run0_eq

private def box12112_17_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram3_run0 0 0 3 6 (-126736633907045) false).map Grid.toRows)
private def box12112_17_gram3_left : Option (Grid 12) := box12112_17_gram3_leftRows.map Grid.ofRows
private theorem box12112_17_gram3_left_eq : splitChild? row12112Orientation.signs box12112_17_gram3_run0 0 0 3 6 (-126736633907045) false = box12112_17_gram3_left := by decide +kernel

private def box12112_17_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram3_run0 0 0 3 6 (-126736633907045) true).map Grid.toRows)
private def box12112_17_gram3_right : Option (Grid 12) := box12112_17_gram3_rightRows.map Grid.ofRows
private theorem box12112_17_gram3_right_eq : splitChild? row12112Orientation.signs box12112_17_gram3_run0 0 0 3 6 (-126736633907045) true = box12112_17_gram3_right := by decide +kernel

private def box12112_17_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram3_left.bind (run row12112Orientation.signs 9 0x976272989287928676838673827372638632))).map Grid.toRows)
private def box12112_17_gram4_run0 : Option (Grid 12) := box12112_17_gram4_run0Rows.map Grid.ofRows
private theorem box12112_17_gram4_run0_eq : (box12112_17_gram3_left.bind (run row12112Orientation.signs 9 0x976272989287928676838673827372638632)) = box12112_17_gram4_run0 := by decide +kernel

private theorem box12112_17_gram4_run : box12112_17_gram3_left.bind (run row12112Orientation.signs 9 0x976272989287928676838673827372638632) = box12112_17_gram4_run0 :=
  box12112_17_gram4_run0_eq

def box12112_17_gram4 : Tree 12 := .close 9 0x976272989287928676838673827372638632
private theorem box12112_17_gram4_checked : box12112_17_gram4.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram3_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram4_run (by decide +kernel)

private def box12112_17_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram3_right.bind (run row12112Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12112_17_gram5_run0 : Option (Grid 12) := box12112_17_gram5_run0Rows.map Grid.ofRows
private theorem box12112_17_gram5_run0_eq : (box12112_17_gram3_right.bind (run row12112Orientation.signs 1 0x7263)) = box12112_17_gram5_run0 := by decide +kernel

private theorem box12112_17_gram5_run : box12112_17_gram3_right.bind (run row12112Orientation.signs 1 0x7263) = box12112_17_gram5_run0 :=
  box12112_17_gram5_run0_eq

private def box12112_17_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram5_run0 0 0 2 8 (-158254647462241) false).map Grid.toRows)
private def box12112_17_gram5_left : Option (Grid 12) := box12112_17_gram5_leftRows.map Grid.ofRows
private theorem box12112_17_gram5_left_eq : splitChild? row12112Orientation.signs box12112_17_gram5_run0 0 0 2 8 (-158254647462241) false = box12112_17_gram5_left := by decide +kernel

private def box12112_17_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram5_run0 0 0 2 8 (-158254647462241) true).map Grid.toRows)
private def box12112_17_gram5_right : Option (Grid 12) := box12112_17_gram5_rightRows.map Grid.ofRows
private theorem box12112_17_gram5_right_eq : splitChild? row12112Orientation.signs box12112_17_gram5_run0 0 0 2 8 (-158254647462241) true = box12112_17_gram5_right := by decide +kernel

private def box12112_17_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram5_left.bind (run row12112Orientation.signs 16 0x9763937263729762763292712130321072982197729692769285768372838632))).map Grid.toRows)
private def box12112_17_gram6_run0 : Option (Grid 12) := box12112_17_gram6_run0Rows.map Grid.ofRows
private theorem box12112_17_gram6_run0_eq : (box12112_17_gram5_left.bind (run row12112Orientation.signs 16 0x9763937263729762763292712130321072982197729692769285768372838632)) = box12112_17_gram6_run0 := by decide +kernel

private theorem box12112_17_gram6_run : box12112_17_gram5_left.bind (run row12112Orientation.signs 16 0x9763937263729762763292712130321072982197729692769285768372838632) = box12112_17_gram6_run0 :=
  box12112_17_gram6_run0_eq

def box12112_17_gram6 : Tree 12 := .close 16 0x9763937263729762763292712130321072982197729692769285768372838632
private theorem box12112_17_gram6_checked : box12112_17_gram6.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram5_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram6_run (by decide +kernel)

private theorem box12112_17_gram7_run : box12112_17_gram5_right.bind (run row12112Orientation.signs 0 0x0) = box12112_17_gram5_right :=
  run_from_zero row12112Orientation.signs 0 box12112_17_gram5_right

private def box12112_17_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram5_right 0 0 2 3 (65878638805472) false).map Grid.toRows)
private def box12112_17_gram7_left : Option (Grid 12) := box12112_17_gram7_leftRows.map Grid.ofRows
private theorem box12112_17_gram7_left_eq : splitChild? row12112Orientation.signs box12112_17_gram5_right 0 0 2 3 (65878638805472) false = box12112_17_gram7_left := by decide +kernel

private def box12112_17_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram5_right 0 0 2 3 (65878638805472) true).map Grid.toRows)
private def box12112_17_gram7_right : Option (Grid 12) := box12112_17_gram7_rightRows.map Grid.ofRows
private theorem box12112_17_gram7_right_eq : splitChild? row12112Orientation.signs box12112_17_gram5_right 0 0 2 3 (65878638805472) true = box12112_17_gram7_right := by decide +kernel

private def box12112_17_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram7_left.bind (run row12112Orientation.signs 2 0x72832130))).map Grid.toRows)
private def box12112_17_gram8_run0 : Option (Grid 12) := box12112_17_gram8_run0Rows.map Grid.ofRows
private theorem box12112_17_gram8_run0_eq : (box12112_17_gram7_left.bind (run row12112Orientation.signs 2 0x72832130)) = box12112_17_gram8_run0 := by decide +kernel

private theorem box12112_17_gram8_run : box12112_17_gram7_left.bind (run row12112Orientation.signs 2 0x72832130) = box12112_17_gram8_run0 :=
  box12112_17_gram8_run0_eq

private def box12112_17_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram8_run0 0 0 3 6 (-102890245320763) false).map Grid.toRows)
private def box12112_17_gram8_left : Option (Grid 12) := box12112_17_gram8_leftRows.map Grid.ofRows
private theorem box12112_17_gram8_left_eq : splitChild? row12112Orientation.signs box12112_17_gram8_run0 0 0 3 6 (-102890245320763) false = box12112_17_gram8_left := by decide +kernel

private def box12112_17_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram8_run0 0 0 3 6 (-102890245320763) true).map Grid.toRows)
private def box12112_17_gram8_right : Option (Grid 12) := box12112_17_gram8_rightRows.map Grid.ofRows
private theorem box12112_17_gram8_right_eq : splitChild? row12112Orientation.signs box12112_17_gram8_run0 0 0 3 6 (-102890245320763) true = box12112_17_gram8_right := by decide +kernel

private def box12112_17_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram8_left.bind (run row12112Orientation.signs 17 0x63959563958293629271639872989276658293729362928676838673726386326532))).map Grid.toRows)
private def box12112_17_gram9_run0 : Option (Grid 12) := box12112_17_gram9_run0Rows.map Grid.ofRows
private theorem box12112_17_gram9_run0_eq : (box12112_17_gram8_left.bind (run row12112Orientation.signs 17 0x63959563958293629271639872989276658293729362928676838673726386326532)) = box12112_17_gram9_run0 := by decide +kernel

private theorem box12112_17_gram9_run : box12112_17_gram8_left.bind (run row12112Orientation.signs 17 0x63959563958293629271639872989276658293729362928676838673726386326532) = box12112_17_gram9_run0 :=
  box12112_17_gram9_run0_eq

def box12112_17_gram9 : Tree 12 := .close 17 0x63959563958293629271639872989276658293729362928676838673726386326532
private theorem box12112_17_gram9_checked : box12112_17_gram9.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram8_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram9_run (by decide +kernel)

private def box12112_17_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram8_right.bind (run row12112Orientation.signs 2 0x86737263))).map Grid.toRows)
private def box12112_17_gram10_run0 : Option (Grid 12) := box12112_17_gram10_run0Rows.map Grid.ofRows
private theorem box12112_17_gram10_run0_eq : (box12112_17_gram8_right.bind (run row12112Orientation.signs 2 0x86737263)) = box12112_17_gram10_run0 := by decide +kernel

private theorem box12112_17_gram10_run : box12112_17_gram8_right.bind (run row12112Orientation.signs 2 0x86737263) = box12112_17_gram10_run0 :=
  box12112_17_gram10_run0_eq

private def box12112_17_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram10_run0 0 0 2 8 (-136581624801917) false).map Grid.toRows)
private def box12112_17_gram10_left : Option (Grid 12) := box12112_17_gram10_leftRows.map Grid.ofRows
private theorem box12112_17_gram10_left_eq : splitChild? row12112Orientation.signs box12112_17_gram10_run0 0 0 2 8 (-136581624801917) false = box12112_17_gram10_left := by decide +kernel

private def box12112_17_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram10_run0 0 0 2 8 (-136581624801917) true).map Grid.toRows)
private def box12112_17_gram10_right : Option (Grid 12) := box12112_17_gram10_rightRows.map Grid.ofRows
private theorem box12112_17_gram10_right_eq : splitChild? row12112Orientation.signs box12112_17_gram10_run0 0 0 2 8 (-136581624801917) true = box12112_17_gram10_right := by decide +kernel

private def box12112_17_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram10_left.bind (run row12112Orientation.signs 18 0x639565939563958293629271639872989276936595829172927192867683728365828632))).map Grid.toRows)
private def box12112_17_gram11_run0 : Option (Grid 12) := box12112_17_gram11_run0Rows.map Grid.ofRows
private theorem box12112_17_gram11_run0_eq : (box12112_17_gram10_left.bind (run row12112Orientation.signs 18 0x639565939563958293629271639872989276936595829172927192867683728365828632)) = box12112_17_gram11_run0 := by decide +kernel

private theorem box12112_17_gram11_run : box12112_17_gram10_left.bind (run row12112Orientation.signs 18 0x639565939563958293629271639872989276936595829172927192867683728365828632) = box12112_17_gram11_run0 :=
  box12112_17_gram11_run0_eq

def box12112_17_gram11 : Tree 12 := .close 18 0x639565939563958293629271639872989276936595829172927192867683728365828632
private theorem box12112_17_gram11_checked : box12112_17_gram11.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram10_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram11_run (by decide +kernel)

private theorem box12112_17_gram12_run : box12112_17_gram10_right.bind (run row12112Orientation.signs 0 0x0) = box12112_17_gram10_right :=
  run_from_zero row12112Orientation.signs 0 box12112_17_gram10_right

private def box12112_17_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram10_right 0 0 2 3 (44326308496581) false).map Grid.toRows)
private def box12112_17_gram12_left : Option (Grid 12) := box12112_17_gram12_leftRows.map Grid.ofRows
private theorem box12112_17_gram12_left_eq : splitChild? row12112Orientation.signs box12112_17_gram10_right 0 0 2 3 (44326308496581) false = box12112_17_gram12_left := by decide +kernel

private def box12112_17_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram10_right 0 0 2 3 (44326308496581) true).map Grid.toRows)
private def box12112_17_gram12_right : Option (Grid 12) := box12112_17_gram12_rightRows.map Grid.ofRows
private theorem box12112_17_gram12_right_eq : splitChild? row12112Orientation.signs box12112_17_gram10_right 0 0 2 3 (44326308496581) true = box12112_17_gram12_right := by decide +kernel

private def box12112_17_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram12_left.bind (run row12112Orientation.signs 3 0x927172832130))).map Grid.toRows)
private def box12112_17_gram13_run0 : Option (Grid 12) := box12112_17_gram13_run0Rows.map Grid.ofRows
private theorem box12112_17_gram13_run0_eq : (box12112_17_gram12_left.bind (run row12112Orientation.signs 3 0x927172832130)) = box12112_17_gram13_run0 := by decide +kernel

private theorem box12112_17_gram13_run : box12112_17_gram12_left.bind (run row12112Orientation.signs 3 0x927172832130) = box12112_17_gram13_run0 :=
  box12112_17_gram13_run0_eq

private def box12112_17_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram13_run0 0 0 3 6 (-90967051027622) false).map Grid.toRows)
private def box12112_17_gram13_left : Option (Grid 12) := box12112_17_gram13_leftRows.map Grid.ofRows
private theorem box12112_17_gram13_left_eq : splitChild? row12112Orientation.signs box12112_17_gram13_run0 0 0 3 6 (-90967051027622) false = box12112_17_gram13_left := by decide +kernel

private def box12112_17_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram13_run0 0 0 3 6 (-90967051027622) true).map Grid.toRows)
private def box12112_17_gram13_right : Option (Grid 12) := box12112_17_gram13_rightRows.map Grid.ofRows
private theorem box12112_17_gram13_right_eq : splitChild? row12112Orientation.signs box12112_17_gram13_run0 0 0 3 6 (-90967051027622) true = box12112_17_gram13_right := by decide +kernel

private def box12112_17_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram13_left.bind (run row12112Orientation.signs 8 0x92859563936265326398928693628632))).map Grid.toRows)
private def box12112_17_gram14_run0 : Option (Grid 12) := box12112_17_gram14_run0Rows.map Grid.ofRows
private theorem box12112_17_gram14_run0_eq : (box12112_17_gram13_left.bind (run row12112Orientation.signs 8 0x92859563936265326398928693628632)) = box12112_17_gram14_run0 := by decide +kernel

private theorem box12112_17_gram14_run : box12112_17_gram13_left.bind (run row12112Orientation.signs 8 0x92859563936265326398928693628632) = box12112_17_gram14_run0 :=
  box12112_17_gram14_run0_eq

def box12112_17_gram14 : Tree 12 := .close 8 0x92859563936265326398928693628632
private theorem box12112_17_gram14_checked : box12112_17_gram14.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram13_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram14_run (by decide +kernel)

private def box12112_17_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram13_right.bind (run row12112Orientation.signs 12 0x928595636532639892868632639893659582928686326532))).map Grid.toRows)
private def box12112_17_gram15_run0 : Option (Grid 12) := box12112_17_gram15_run0Rows.map Grid.ofRows
private theorem box12112_17_gram15_run0_eq : (box12112_17_gram13_right.bind (run row12112Orientation.signs 12 0x928595636532639892868632639893659582928686326532)) = box12112_17_gram15_run0 := by decide +kernel

private theorem box12112_17_gram15_run : box12112_17_gram13_right.bind (run row12112Orientation.signs 12 0x928595636532639892868632639893659582928686326532) = box12112_17_gram15_run0 :=
  box12112_17_gram15_run0_eq

def box12112_17_gram15 : Tree 12 := .close 12 0x928595636532639892868632639893659582928686326532
private theorem box12112_17_gram15_checked : box12112_17_gram15.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram13_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram15_run (by decide +kernel)

def box12112_17_gram13 : Tree 12 := .split 3 0x927172832130 3 6 (-90967051027622) box12112_17_gram14 box12112_17_gram15
private theorem box12112_17_gram13_checked : box12112_17_gram13.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram12_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram13_run box12112_17_gram13_left_eq box12112_17_gram13_right_eq box12112_17_gram14_checked box12112_17_gram15_checked

private def box12112_17_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram12_right.bind (run row12112Orientation.signs 9 0x976276329271729692867683863292712130))).map Grid.toRows)
private def box12112_17_gram16_run0 : Option (Grid 12) := box12112_17_gram16_run0Rows.map Grid.ofRows
private theorem box12112_17_gram16_run0_eq : (box12112_17_gram12_right.bind (run row12112Orientation.signs 9 0x976276329271729692867683863292712130)) = box12112_17_gram16_run0 := by decide +kernel

private theorem box12112_17_gram16_run : box12112_17_gram12_right.bind (run row12112Orientation.signs 9 0x976276329271729692867683863292712130) = box12112_17_gram16_run0 :=
  box12112_17_gram16_run0_eq

def box12112_17_gram16 : Tree 12 := .close 9 0x976276329271729692867683863292712130
private theorem box12112_17_gram16_checked : box12112_17_gram16.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram12_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram16_run (by decide +kernel)

def box12112_17_gram12 : Tree 12 := .split 0 0x0 2 3 (44326308496581) box12112_17_gram13 box12112_17_gram16
private theorem box12112_17_gram12_checked : box12112_17_gram12.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram10_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram12_run box12112_17_gram12_left_eq box12112_17_gram12_right_eq box12112_17_gram13_checked box12112_17_gram16_checked

def box12112_17_gram10 : Tree 12 := .split 2 0x86737263 2 8 (-136581624801917) box12112_17_gram11 box12112_17_gram12
private theorem box12112_17_gram10_checked : box12112_17_gram10.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram8_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram10_run box12112_17_gram10_left_eq box12112_17_gram10_right_eq box12112_17_gram11_checked box12112_17_gram12_checked

def box12112_17_gram8 : Tree 12 := .split 2 0x72832130 3 6 (-102890245320763) box12112_17_gram9 box12112_17_gram10
private theorem box12112_17_gram8_checked : box12112_17_gram8.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram7_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram8_run box12112_17_gram8_left_eq box12112_17_gram8_right_eq box12112_17_gram9_checked box12112_17_gram10_checked

private def box12112_17_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram7_right.bind (run row12112Orientation.signs 10 0x9276928576837283726395628632653292712130))).map Grid.toRows)
private def box12112_17_gram17_run0 : Option (Grid 12) := box12112_17_gram17_run0Rows.map Grid.ofRows
private theorem box12112_17_gram17_run0_eq : (box12112_17_gram7_right.bind (run row12112Orientation.signs 10 0x9276928576837283726395628632653292712130)) = box12112_17_gram17_run0 := by decide +kernel

private theorem box12112_17_gram17_run : box12112_17_gram7_right.bind (run row12112Orientation.signs 10 0x9276928576837283726395628632653292712130) = box12112_17_gram17_run0 :=
  box12112_17_gram17_run0_eq

def box12112_17_gram17 : Tree 12 := .close 10 0x9276928576837283726395628632653292712130
private theorem box12112_17_gram17_checked : box12112_17_gram17.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram7_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram17_run (by decide +kernel)

def box12112_17_gram7 : Tree 12 := .split 0 0x0 2 3 (65878638805472) box12112_17_gram8 box12112_17_gram17
private theorem box12112_17_gram7_checked : box12112_17_gram7.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram5_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram7_run box12112_17_gram7_left_eq box12112_17_gram7_right_eq box12112_17_gram8_checked box12112_17_gram17_checked

def box12112_17_gram5 : Tree 12 := .split 1 0x7263 2 8 (-158254647462241) box12112_17_gram6 box12112_17_gram7
private theorem box12112_17_gram5_checked : box12112_17_gram5.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram3_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram5_run box12112_17_gram5_left_eq box12112_17_gram5_right_eq box12112_17_gram6_checked box12112_17_gram7_checked

def box12112_17_gram3 : Tree 12 := .split 1 0x7283 3 6 (-126736633907045) box12112_17_gram4 box12112_17_gram5
private theorem box12112_17_gram3_checked : box12112_17_gram3.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram2_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram3_run box12112_17_gram3_left_eq box12112_17_gram3_right_eq box12112_17_gram4_checked box12112_17_gram5_checked

private theorem box12112_17_gram18_run : box12112_17_gram2_right.bind (run row12112Orientation.signs 0 0x0) = box12112_17_gram2_right :=
  run_from_zero row12112Orientation.signs 0 box12112_17_gram2_right

private def box12112_17_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram2_right 0 0 3 6 (-126736633907045) false).map Grid.toRows)
private def box12112_17_gram18_left : Option (Grid 12) := box12112_17_gram18_leftRows.map Grid.ofRows
private theorem box12112_17_gram18_left_eq : splitChild? row12112Orientation.signs box12112_17_gram2_right 0 0 3 6 (-126736633907045) false = box12112_17_gram18_left := by decide +kernel

private def box12112_17_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram2_right 0 0 3 6 (-126736633907045) true).map Grid.toRows)
private def box12112_17_gram18_right : Option (Grid 12) := box12112_17_gram18_rightRows.map Grid.ofRows
private theorem box12112_17_gram18_right_eq : splitChild? row12112Orientation.signs box12112_17_gram2_right 0 0 3 6 (-126736633907045) true = box12112_17_gram18_right := by decide +kernel

private def box12112_17_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram18_left.bind (run row12112Orientation.signs 10 0x9362326060323260863092b66173b26360323260))).map Grid.toRows)
private def box12112_17_gram19_run0 : Option (Grid 12) := box12112_17_gram19_run0Rows.map Grid.ofRows
private theorem box12112_17_gram19_run0_eq : (box12112_17_gram18_left.bind (run row12112Orientation.signs 10 0x9362326060323260863092b66173b26360323260)) = box12112_17_gram19_run0 := by decide +kernel

private theorem box12112_17_gram19_run : box12112_17_gram18_left.bind (run row12112Orientation.signs 10 0x9362326060323260863092b66173b26360323260) = box12112_17_gram19_run0 :=
  box12112_17_gram19_run0_eq

private def box12112_17_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram19_run0 0 0 2 8 (-68841290164642) false).map Grid.toRows)
private def box12112_17_gram19_left : Option (Grid 12) := box12112_17_gram19_leftRows.map Grid.ofRows
private theorem box12112_17_gram19_left_eq : splitChild? row12112Orientation.signs box12112_17_gram19_run0 0 0 2 8 (-68841290164642) false = box12112_17_gram19_left := by decide +kernel

private def box12112_17_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram19_run0 0 0 2 8 (-68841290164642) true).map Grid.toRows)
private def box12112_17_gram19_right : Option (Grid 12) := box12112_17_gram19_rightRows.map Grid.ofRows
private theorem box12112_17_gram19_right_eq : splitChild? row12112Orientation.signs box12112_17_gram19_run0 0 0 2 8 (-68841290164642) true = box12112_17_gram19_right := by decide +kernel

private def box12112_17_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram19_left.bind (run row12112Orientation.signs 9 0x639886739362639892868673639886738632))).map Grid.toRows)
private def box12112_17_gram20_run0 : Option (Grid 12) := box12112_17_gram20_run0Rows.map Grid.ofRows
private theorem box12112_17_gram20_run0_eq : (box12112_17_gram19_left.bind (run row12112Orientation.signs 9 0x639886739362639892868673639886738632)) = box12112_17_gram20_run0 := by decide +kernel

private theorem box12112_17_gram20_run : box12112_17_gram19_left.bind (run row12112Orientation.signs 9 0x639886739362639892868673639886738632) = box12112_17_gram20_run0 :=
  box12112_17_gram20_run0_eq

def box12112_17_gram20 : Tree 12 := .close 9 0x639886739362639892868673639886738632
private theorem box12112_17_gram20_checked : box12112_17_gram20.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram19_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram20_run (by decide +kernel)

private def box12112_17_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram19_right.bind (run row12112Orientation.signs 5 0x63988673639886737063))).map Grid.toRows)
private def box12112_17_gram21_run0 : Option (Grid 12) := box12112_17_gram21_run0Rows.map Grid.ofRows
private theorem box12112_17_gram21_run0_eq : (box12112_17_gram19_right.bind (run row12112Orientation.signs 5 0x63988673639886737063)) = box12112_17_gram21_run0 := by decide +kernel

private theorem box12112_17_gram21_run : box12112_17_gram19_right.bind (run row12112Orientation.signs 5 0x63988673639886737063) = box12112_17_gram21_run0 :=
  box12112_17_gram21_run0_eq

private def box12112_17_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram21_run0 0 0 2 3 (48515439183982) false).map Grid.toRows)
private def box12112_17_gram21_left : Option (Grid 12) := box12112_17_gram21_leftRows.map Grid.ofRows
private theorem box12112_17_gram21_left_eq : splitChild? row12112Orientation.signs box12112_17_gram21_run0 0 0 2 3 (48515439183982) false = box12112_17_gram21_left := by decide +kernel

private def box12112_17_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram21_run0 0 0 2 3 (48515439183982) true).map Grid.toRows)
private def box12112_17_gram21_right : Option (Grid 12) := box12112_17_gram21_rightRows.map Grid.ofRows
private theorem box12112_17_gram21_right_eq : splitChild? row12112Orientation.signs box12112_17_gram21_run0 0 0 2 3 (48515439183982) true = box12112_17_gram21_right := by decide +kernel

private def box12112_17_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram21_left.bind (run row12112Orientation.signs 31 0x8296927676839283936286329271218063989286937591838673918281322180813063989587867380738163753286306130639872838673936260327230))).map Grid.toRows)
private def box12112_17_gram22_run0 : Option (Grid 12) := box12112_17_gram22_run0Rows.map Grid.ofRows
private theorem box12112_17_gram22_run0_eq : (box12112_17_gram21_left.bind (run row12112Orientation.signs 31 0x8296927676839283936286329271218063989286937591838673918281322180813063989587867380738163753286306130639872838673936260327230)) = box12112_17_gram22_run0 := by decide +kernel

private theorem box12112_17_gram22_run : box12112_17_gram21_left.bind (run row12112Orientation.signs 31 0x8296927676839283936286329271218063989286937591838673918281322180813063989587867380738163753286306130639872838673936260327230) = box12112_17_gram22_run0 :=
  box12112_17_gram22_run0_eq

def box12112_17_gram22 : Tree 12 := .close 31 0x8296927676839283936286329271218063989286937591838673918281322180813063989587867380738163753286306130639872838673936260327230
private theorem box12112_17_gram22_checked : box12112_17_gram22.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram21_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram22_run (by decide +kernel)

private def box12112_17_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram21_right.bind (run row12112Orientation.signs 3 0x62b5b2636532))).map Grid.toRows)
private def box12112_17_gram23_run0 : Option (Grid 12) := box12112_17_gram23_run0Rows.map Grid.ofRows
private theorem box12112_17_gram23_run0_eq : (box12112_17_gram21_right.bind (run row12112Orientation.signs 3 0x62b5b2636532)) = box12112_17_gram23_run0 := by decide +kernel

private theorem box12112_17_gram23_run : box12112_17_gram21_right.bind (run row12112Orientation.signs 3 0x62b5b2636532) = box12112_17_gram23_run0 :=
  box12112_17_gram23_run0_eq

def box12112_17_gram23 : Tree 12 := .close 3 0x62b5b2636532
private theorem box12112_17_gram23_checked : box12112_17_gram23.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram21_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram23_run (by decide +kernel)

def box12112_17_gram21 : Tree 12 := .split 5 0x63988673639886737063 2 3 (48515439183982) box12112_17_gram22 box12112_17_gram23
private theorem box12112_17_gram21_checked : box12112_17_gram21.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram19_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram21_run box12112_17_gram21_left_eq box12112_17_gram21_right_eq box12112_17_gram22_checked box12112_17_gram23_checked

def box12112_17_gram19 : Tree 12 := .split 10 0x9362326060323260863092b66173b26360323260 2 8 (-68841290164642) box12112_17_gram20 box12112_17_gram21
private theorem box12112_17_gram19_checked : box12112_17_gram19.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram18_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram19_run box12112_17_gram19_left_eq box12112_17_gram19_right_eq box12112_17_gram20_checked box12112_17_gram21_checked

private def box12112_17_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram18_right.bind (run row12112Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12112_17_gram24_run0 : Option (Grid 12) := box12112_17_gram24_run0Rows.map Grid.ofRows
private theorem box12112_17_gram24_run0_eq : (box12112_17_gram18_right.bind (run row12112Orientation.signs 1 0x7263)) = box12112_17_gram24_run0 := by decide +kernel

private theorem box12112_17_gram24_run : box12112_17_gram18_right.bind (run row12112Orientation.signs 1 0x7263) = box12112_17_gram24_run0 :=
  box12112_17_gram24_run0_eq

private def box12112_17_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram24_run0 0 0 2 8 (-68841290164642) false).map Grid.toRows)
private def box12112_17_gram24_left : Option (Grid 12) := box12112_17_gram24_leftRows.map Grid.ofRows
private theorem box12112_17_gram24_left_eq : splitChild? row12112Orientation.signs box12112_17_gram24_run0 0 0 2 8 (-68841290164642) false = box12112_17_gram24_left := by decide +kernel

private def box12112_17_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram24_run0 0 0 2 8 (-68841290164642) true).map Grid.toRows)
private def box12112_17_gram24_right : Option (Grid 12) := box12112_17_gram24_rightRows.map Grid.ofRows
private theorem box12112_17_gram24_right_eq : splitChild? row12112Orientation.signs box12112_17_gram24_run0 0 0 2 8 (-68841290164642) true = box12112_17_gram24_right := by decide +kernel

private theorem box12112_17_gram25_run : box12112_17_gram24_left.bind (run row12112Orientation.signs 0 0x0) = box12112_17_gram24_left :=
  run_from_zero row12112Orientation.signs 0 box12112_17_gram24_left

private def box12112_17_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram24_left 0 0 2 3 (65878638805472) false).map Grid.toRows)
private def box12112_17_gram25_left : Option (Grid 12) := box12112_17_gram25_leftRows.map Grid.ofRows
private theorem box12112_17_gram25_left_eq : splitChild? row12112Orientation.signs box12112_17_gram24_left 0 0 2 3 (65878638805472) false = box12112_17_gram25_left := by decide +kernel

private def box12112_17_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram24_left 0 0 2 3 (65878638805472) true).map Grid.toRows)
private def box12112_17_gram25_right : Option (Grid 12) := box12112_17_gram25_rightRows.map Grid.ofRows
private theorem box12112_17_gram25_right_eq : splitChild? row12112Orientation.signs box12112_17_gram24_left 0 0 2 3 (65878638805472) true = box12112_17_gram25_right := by decide +kernel

private def box12112_17_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram25_left.bind (run row12112Orientation.signs 1 0x6032))).map Grid.toRows)
private def box12112_17_gram26_run0 : Option (Grid 12) := box12112_17_gram26_run0Rows.map Grid.ofRows
private theorem box12112_17_gram26_run0_eq : (box12112_17_gram25_left.bind (run row12112Orientation.signs 1 0x6032)) = box12112_17_gram26_run0 := by decide +kernel

private theorem box12112_17_gram26_run : box12112_17_gram25_left.bind (run row12112Orientation.signs 1 0x6032) = box12112_17_gram26_run0 :=
  box12112_17_gram26_run0_eq

private def box12112_17_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram26_run0 0 0 3 6 (-102890245320763) false).map Grid.toRows)
private def box12112_17_gram26_left : Option (Grid 12) := box12112_17_gram26_leftRows.map Grid.ofRows
private theorem box12112_17_gram26_left_eq : splitChild? row12112Orientation.signs box12112_17_gram26_run0 0 0 3 6 (-102890245320763) false = box12112_17_gram26_left := by decide +kernel

private def box12112_17_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram26_run0 0 0 3 6 (-102890245320763) true).map Grid.toRows)
private def box12112_17_gram26_right : Option (Grid 12) := box12112_17_gram26_rightRows.map Grid.ofRows
private theorem box12112_17_gram26_right_eq : splitChild? row12112Orientation.signs box12112_17_gram26_run0 0 0 3 6 (-102890245320763) true = box12112_17_gram26_right := by decide +kernel

private def box12112_17_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram26_left.bind (run row12112Orientation.signs 3 0x92b68673b263))).map Grid.toRows)
private def box12112_17_gram27_run0 : Option (Grid 12) := box12112_17_gram27_run0Rows.map Grid.ofRows
private theorem box12112_17_gram27_run0_eq : (box12112_17_gram26_left.bind (run row12112Orientation.signs 3 0x92b68673b263)) = box12112_17_gram27_run0 := by decide +kernel

private theorem box12112_17_gram27_run : box12112_17_gram26_left.bind (run row12112Orientation.signs 3 0x92b68673b263) = box12112_17_gram27_run0 :=
  box12112_17_gram27_run0_eq

private def box12112_17_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram27_run0 0 0 2 8 (-91874946153118) false).map Grid.toRows)
private def box12112_17_gram27_left : Option (Grid 12) := box12112_17_gram27_leftRows.map Grid.ofRows
private theorem box12112_17_gram27_left_eq : splitChild? row12112Orientation.signs box12112_17_gram27_run0 0 0 2 8 (-91874946153118) false = box12112_17_gram27_left := by decide +kernel

private def box12112_17_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram27_run0 0 0 2 8 (-91874946153118) true).map Grid.toRows)
private def box12112_17_gram27_right : Option (Grid 12) := box12112_17_gram27_rightRows.map Grid.ofRows
private theorem box12112_17_gram27_right_eq : splitChild? row12112Orientation.signs box12112_17_gram27_run0 0 0 2 8 (-91874946153118) true = box12112_17_gram27_right := by decide +kernel

private def box12112_17_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram27_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_17_gram28_run0 : Option (Grid 12) := box12112_17_gram28_run0Rows.map Grid.ofRows
private theorem box12112_17_gram28_run0_eq : (box12112_17_gram27_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_17_gram28_run0 := by decide +kernel

private theorem box12112_17_gram28_run : box12112_17_gram27_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_17_gram28_run0 :=
  box12112_17_gram28_run0_eq

private def box12112_17_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram28_run0 0 0 2 3 (44326308496581) false).map Grid.toRows)
private def box12112_17_gram28_left : Option (Grid 12) := box12112_17_gram28_leftRows.map Grid.ofRows
private theorem box12112_17_gram28_left_eq : splitChild? row12112Orientation.signs box12112_17_gram28_run0 0 0 2 3 (44326308496581) false = box12112_17_gram28_left := by decide +kernel

private def box12112_17_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram28_run0 0 0 2 3 (44326308496581) true).map Grid.toRows)
private def box12112_17_gram28_right : Option (Grid 12) := box12112_17_gram28_rightRows.map Grid.ofRows
private theorem box12112_17_gram28_right_eq : splitChild? row12112Orientation.signs box12112_17_gram28_run0 0 0 2 3 (44326308496581) true = box12112_17_gram28_right := by decide +kernel

private def box12112_17_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram28_left.bind (run row12112Orientation.signs 17 0x92769285768395639362863265326398928693628632639893629287728353828632))).map Grid.toRows)
private def box12112_17_gram29_run0 : Option (Grid 12) := box12112_17_gram29_run0Rows.map Grid.ofRows
private theorem box12112_17_gram29_run0_eq : (box12112_17_gram28_left.bind (run row12112Orientation.signs 17 0x92769285768395639362863265326398928693628632639893629287728353828632)) = box12112_17_gram29_run0 := by decide +kernel

private theorem box12112_17_gram29_run : box12112_17_gram28_left.bind (run row12112Orientation.signs 17 0x92769285768395639362863265326398928693628632639893629287728353828632) = box12112_17_gram29_run0 :=
  box12112_17_gram29_run0_eq

def box12112_17_gram29 : Tree 12 := .close 17 0x92769285768395639362863265326398928693628632639893629287728353828632
private theorem box12112_17_gram29_checked : box12112_17_gram29.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram28_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram29_run (by decide +kernel)

private def box12112_17_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram28_right.bind (run row12112Orientation.signs 8 0x20877296928676837283863292712130))).map Grid.toRows)
private def box12112_17_gram30_run0 : Option (Grid 12) := box12112_17_gram30_run0Rows.map Grid.ofRows
private theorem box12112_17_gram30_run0_eq : (box12112_17_gram28_right.bind (run row12112Orientation.signs 8 0x20877296928676837283863292712130)) = box12112_17_gram30_run0 := by decide +kernel

private theorem box12112_17_gram30_run : box12112_17_gram28_right.bind (run row12112Orientation.signs 8 0x20877296928676837283863292712130) = box12112_17_gram30_run0 :=
  box12112_17_gram30_run0_eq

def box12112_17_gram30 : Tree 12 := .close 8 0x20877296928676837283863292712130
private theorem box12112_17_gram30_checked : box12112_17_gram30.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram28_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram30_run (by decide +kernel)

def box12112_17_gram28 : Tree 12 := .split 1 0x7283 2 3 (44326308496581) box12112_17_gram29 box12112_17_gram30
private theorem box12112_17_gram28_checked : box12112_17_gram28.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram27_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram28_run box12112_17_gram28_left_eq box12112_17_gram28_right_eq box12112_17_gram29_checked box12112_17_gram30_checked

private theorem box12112_17_gram31_run : box12112_17_gram27_right.bind (run row12112Orientation.signs 0 0x0) = box12112_17_gram27_right :=
  run_from_zero row12112Orientation.signs 0 box12112_17_gram27_right

private def box12112_17_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram27_right 0 0 2 3 (44326308496581) false).map Grid.toRows)
private def box12112_17_gram31_left : Option (Grid 12) := box12112_17_gram31_leftRows.map Grid.ofRows
private theorem box12112_17_gram31_left_eq : splitChild? row12112Orientation.signs box12112_17_gram27_right 0 0 2 3 (44326308496581) false = box12112_17_gram31_left := by decide +kernel

private def box12112_17_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram27_right 0 0 2 3 (44326308496581) true).map Grid.toRows)
private def box12112_17_gram31_right : Option (Grid 12) := box12112_17_gram31_rightRows.map Grid.ofRows
private theorem box12112_17_gram31_right_eq : splitChild? row12112Orientation.signs box12112_17_gram27_right 0 0 2 3 (44326308496581) true = box12112_17_gram31_right := by decide +kernel

private def box12112_17_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram31_left.bind (run row12112Orientation.signs 12 0x829692767683928393628632639893629287928672838632))).map Grid.toRows)
private def box12112_17_gram32_run0 : Option (Grid 12) := box12112_17_gram32_run0Rows.map Grid.ofRows
private theorem box12112_17_gram32_run0_eq : (box12112_17_gram31_left.bind (run row12112Orientation.signs 12 0x829692767683928393628632639893629287928672838632)) = box12112_17_gram32_run0 := by decide +kernel

private theorem box12112_17_gram32_run : box12112_17_gram31_left.bind (run row12112Orientation.signs 12 0x829692767683928393628632639893629287928672838632) = box12112_17_gram32_run0 :=
  box12112_17_gram32_run0_eq

def box12112_17_gram32 : Tree 12 := .close 12 0x829692767683928393628632639893629287928672838632
private theorem box12112_17_gram32_checked : box12112_17_gram32.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram31_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram32_run (by decide +kernel)

private def box12112_17_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram31_right.bind (run row12112Orientation.signs 14 0x96839382863263988296928393629271928672839182863281322130))).map Grid.toRows)
private def box12112_17_gram33_run0 : Option (Grid 12) := box12112_17_gram33_run0Rows.map Grid.ofRows
private theorem box12112_17_gram33_run0_eq : (box12112_17_gram31_right.bind (run row12112Orientation.signs 14 0x96839382863263988296928393629271928672839182863281322130)) = box12112_17_gram33_run0 := by decide +kernel

private theorem box12112_17_gram33_run : box12112_17_gram31_right.bind (run row12112Orientation.signs 14 0x96839382863263988296928393629271928672839182863281322130) = box12112_17_gram33_run0 :=
  box12112_17_gram33_run0_eq

def box12112_17_gram33 : Tree 12 := .close 14 0x96839382863263988296928393629271928672839182863281322130
private theorem box12112_17_gram33_checked : box12112_17_gram33.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram31_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram33_run (by decide +kernel)

def box12112_17_gram31 : Tree 12 := .split 0 0x0 2 3 (44326308496581) box12112_17_gram32 box12112_17_gram33
private theorem box12112_17_gram31_checked : box12112_17_gram31.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram27_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram31_run box12112_17_gram31_left_eq box12112_17_gram31_right_eq box12112_17_gram32_checked box12112_17_gram33_checked

def box12112_17_gram27 : Tree 12 := .split 3 0x92b68673b263 2 8 (-91874946153118) box12112_17_gram28 box12112_17_gram31
private theorem box12112_17_gram27_checked : box12112_17_gram27.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram26_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram27_run box12112_17_gram27_left_eq box12112_17_gram27_right_eq box12112_17_gram28_checked box12112_17_gram31_checked

private def box12112_17_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram26_right.bind (run row12112Orientation.signs 2 0x86736130))).map Grid.toRows)
private def box12112_17_gram34_run0 : Option (Grid 12) := box12112_17_gram34_run0Rows.map Grid.ofRows
private theorem box12112_17_gram34_run0_eq : (box12112_17_gram26_right.bind (run row12112Orientation.signs 2 0x86736130)) = box12112_17_gram34_run0 := by decide +kernel

private theorem box12112_17_gram34_run : box12112_17_gram26_right.bind (run row12112Orientation.signs 2 0x86736130) = box12112_17_gram34_run0 :=
  box12112_17_gram34_run0_eq

private def box12112_17_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram34_run0 0 0 2 8 (-91874946153118) false).map Grid.toRows)
private def box12112_17_gram34_left : Option (Grid 12) := box12112_17_gram34_leftRows.map Grid.ofRows
private theorem box12112_17_gram34_left_eq : splitChild? row12112Orientation.signs box12112_17_gram34_run0 0 0 2 8 (-91874946153118) false = box12112_17_gram34_left := by decide +kernel

private def box12112_17_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram34_run0 0 0 2 8 (-91874946153118) true).map Grid.toRows)
private def box12112_17_gram34_right : Option (Grid 12) := box12112_17_gram34_rightRows.map Grid.ofRows
private theorem box12112_17_gram34_right_eq : splitChild? row12112Orientation.signs box12112_17_gram34_run0 0 0 2 8 (-91874946153118) true = box12112_17_gram34_right := by decide +kernel

private theorem box12112_17_gram35_run : box12112_17_gram34_left.bind (run row12112Orientation.signs 0 0x0) = box12112_17_gram34_left :=
  run_from_zero row12112Orientation.signs 0 box12112_17_gram34_left

private def box12112_17_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram34_left 0 0 2 3 (44326308496581) false).map Grid.toRows)
private def box12112_17_gram35_left : Option (Grid 12) := box12112_17_gram35_leftRows.map Grid.ofRows
private theorem box12112_17_gram35_left_eq : splitChild? row12112Orientation.signs box12112_17_gram34_left 0 0 2 3 (44326308496581) false = box12112_17_gram35_left := by decide +kernel

private def box12112_17_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram34_left 0 0 2 3 (44326308496581) true).map Grid.toRows)
private def box12112_17_gram35_right : Option (Grid 12) := box12112_17_gram35_rightRows.map Grid.ofRows
private theorem box12112_17_gram35_right_eq : splitChild? row12112Orientation.signs box12112_17_gram34_left 0 0 2 3 (44326308496581) true = box12112_17_gram35_right := by decide +kernel

private def box12112_17_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram35_left.bind (run row12112Orientation.signs 2 0x92877283))).map Grid.toRows)
private def box12112_17_gram36_run0 : Option (Grid 12) := box12112_17_gram36_run0Rows.map Grid.ofRows
private theorem box12112_17_gram36_run0_eq : (box12112_17_gram35_left.bind (run row12112Orientation.signs 2 0x92877283)) = box12112_17_gram36_run0 := by decide +kernel

private theorem box12112_17_gram36_run : box12112_17_gram35_left.bind (run row12112Orientation.signs 2 0x92877283) = box12112_17_gram36_run0 :=
  box12112_17_gram36_run0_eq

private def box12112_17_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram36_run0 0 0 3 6 (-90967051027622) false).map Grid.toRows)
private def box12112_17_gram36_left : Option (Grid 12) := box12112_17_gram36_leftRows.map Grid.ofRows
private theorem box12112_17_gram36_left_eq : splitChild? row12112Orientation.signs box12112_17_gram36_run0 0 0 3 6 (-90967051027622) false = box12112_17_gram36_left := by decide +kernel

private def box12112_17_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram36_run0 0 0 3 6 (-90967051027622) true).map Grid.toRows)
private def box12112_17_gram36_right : Option (Grid 12) := box12112_17_gram36_rightRows.map Grid.ofRows
private theorem box12112_17_gram36_right_eq : splitChild? row12112Orientation.signs box12112_17_gram36_run0 0 0 3 6 (-90967051027622) true = box12112_17_gram36_right := by decide +kernel

private def box12112_17_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram36_left.bind (run row12112Orientation.signs 7 0x6398936595829362928686326532))).map Grid.toRows)
private def box12112_17_gram37_run0 : Option (Grid 12) := box12112_17_gram37_run0Rows.map Grid.ofRows
private theorem box12112_17_gram37_run0_eq : (box12112_17_gram36_left.bind (run row12112Orientation.signs 7 0x6398936595829362928686326532)) = box12112_17_gram37_run0 := by decide +kernel

private theorem box12112_17_gram37_run : box12112_17_gram36_left.bind (run row12112Orientation.signs 7 0x6398936595829362928686326532) = box12112_17_gram37_run0 :=
  box12112_17_gram37_run0_eq

def box12112_17_gram37 : Tree 12 := .close 7 0x6398936595829362928686326532
private theorem box12112_17_gram37_checked : box12112_17_gram37.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram36_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram37_run (by decide +kernel)

private theorem box12112_17_gram38_run : box12112_17_gram36_right.bind (run row12112Orientation.signs 0 0x0) = box12112_17_gram36_right :=
  run_from_zero row12112Orientation.signs 0 box12112_17_gram36_right

private def box12112_17_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram36_right 0 0 2 8 (-103391774147356) false).map Grid.toRows)
private def box12112_17_gram38_left : Option (Grid 12) := box12112_17_gram38_leftRows.map Grid.ofRows
private theorem box12112_17_gram38_left_eq : splitChild? row12112Orientation.signs box12112_17_gram36_right 0 0 2 8 (-103391774147356) false = box12112_17_gram38_left := by decide +kernel

private def box12112_17_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram36_right 0 0 2 8 (-103391774147356) true).map Grid.toRows)
private def box12112_17_gram38_right : Option (Grid 12) := box12112_17_gram38_rightRows.map Grid.ofRows
private theorem box12112_17_gram38_right_eq : splitChild? row12112Orientation.signs box12112_17_gram36_right 0 0 2 8 (-103391774147356) true = box12112_17_gram38_right := by decide +kernel

private def box12112_17_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram38_left.bind (run row12112Orientation.signs 9 0x928692769285768372839563658253828632))).map Grid.toRows)
private def box12112_17_gram39_run0 : Option (Grid 12) := box12112_17_gram39_run0Rows.map Grid.ofRows
private theorem box12112_17_gram39_run0_eq : (box12112_17_gram38_left.bind (run row12112Orientation.signs 9 0x928692769285768372839563658253828632)) = box12112_17_gram39_run0 := by decide +kernel

private theorem box12112_17_gram39_run : box12112_17_gram38_left.bind (run row12112Orientation.signs 9 0x928692769285768372839563658253828632) = box12112_17_gram39_run0 :=
  box12112_17_gram39_run0_eq

def box12112_17_gram39 : Tree 12 := .close 9 0x928692769285768372839563658253828632
private theorem box12112_17_gram39_checked : box12112_17_gram39.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram38_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram39_run (by decide +kernel)

private def box12112_17_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram38_right.bind (run row12112Orientation.signs 8 0x82969276928576839563658253828632))).map Grid.toRows)
private def box12112_17_gram40_run0 : Option (Grid 12) := box12112_17_gram40_run0Rows.map Grid.ofRows
private theorem box12112_17_gram40_run0_eq : (box12112_17_gram38_right.bind (run row12112Orientation.signs 8 0x82969276928576839563658253828632)) = box12112_17_gram40_run0 := by decide +kernel

private theorem box12112_17_gram40_run : box12112_17_gram38_right.bind (run row12112Orientation.signs 8 0x82969276928576839563658253828632) = box12112_17_gram40_run0 :=
  box12112_17_gram40_run0_eq

def box12112_17_gram40 : Tree 12 := .close 8 0x82969276928576839563658253828632
private theorem box12112_17_gram40_checked : box12112_17_gram40.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram38_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram40_run (by decide +kernel)

def box12112_17_gram38 : Tree 12 := .split 0 0x0 2 8 (-103391774147356) box12112_17_gram39 box12112_17_gram40
private theorem box12112_17_gram38_checked : box12112_17_gram38.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram36_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram38_run box12112_17_gram38_left_eq box12112_17_gram38_right_eq box12112_17_gram39_checked box12112_17_gram40_checked

def box12112_17_gram36 : Tree 12 := .split 2 0x92877283 3 6 (-90967051027622) box12112_17_gram37 box12112_17_gram38
private theorem box12112_17_gram36_checked : box12112_17_gram36.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram35_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram36_run box12112_17_gram36_left_eq box12112_17_gram36_right_eq box12112_17_gram37_checked box12112_17_gram38_checked

private def box12112_17_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram35_right.bind (run row12112Orientation.signs 14 0x95629271918281328163817365327132613072835382863260322130))).map Grid.toRows)
private def box12112_17_gram41_run0 : Option (Grid 12) := box12112_17_gram41_run0Rows.map Grid.ofRows
private theorem box12112_17_gram41_run0_eq : (box12112_17_gram35_right.bind (run row12112Orientation.signs 14 0x95629271918281328163817365327132613072835382863260322130)) = box12112_17_gram41_run0 := by decide +kernel

private theorem box12112_17_gram41_run : box12112_17_gram35_right.bind (run row12112Orientation.signs 14 0x95629271918281328163817365327132613072835382863260322130) = box12112_17_gram41_run0 :=
  box12112_17_gram41_run0_eq

private def box12112_17_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram41_run0 0 0 3 6 (-90967051027622) false).map Grid.toRows)
private def box12112_17_gram41_left : Option (Grid 12) := box12112_17_gram41_leftRows.map Grid.ofRows
private theorem box12112_17_gram41_left_eq : splitChild? row12112Orientation.signs box12112_17_gram41_run0 0 0 3 6 (-90967051027622) false = box12112_17_gram41_left := by decide +kernel

private def box12112_17_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram41_run0 0 0 3 6 (-90967051027622) true).map Grid.toRows)
private def box12112_17_gram41_right : Option (Grid 12) := box12112_17_gram41_rightRows.map Grid.ofRows
private theorem box12112_17_gram41_right_eq : splitChild? row12112Orientation.signs box12112_17_gram41_run0 0 0 3 6 (-90967051027622) true = box12112_17_gram41_right := by decide +kernel

private def box12112_17_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram41_left.bind (run row12112Orientation.signs 9 0x928692769285768395639562936286326532))).map Grid.toRows)
private def box12112_17_gram42_run0 : Option (Grid 12) := box12112_17_gram42_run0Rows.map Grid.ofRows
private theorem box12112_17_gram42_run0_eq : (box12112_17_gram41_left.bind (run row12112Orientation.signs 9 0x928692769285768395639562936286326532)) = box12112_17_gram42_run0 := by decide +kernel

private theorem box12112_17_gram42_run : box12112_17_gram41_left.bind (run row12112Orientation.signs 9 0x928692769285768395639562936286326532) = box12112_17_gram42_run0 :=
  box12112_17_gram42_run0_eq

def box12112_17_gram42 : Tree 12 := .close 9 0x928692769285768395639562936286326532
private theorem box12112_17_gram42_checked : box12112_17_gram42.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram41_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram42_run (by decide +kernel)

private def box12112_17_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram41_right.bind (run row12112Orientation.signs 9 0x928686959285956395829362653292868632))).map Grid.toRows)
private def box12112_17_gram43_run0 : Option (Grid 12) := box12112_17_gram43_run0Rows.map Grid.ofRows
private theorem box12112_17_gram43_run0_eq : (box12112_17_gram41_right.bind (run row12112Orientation.signs 9 0x928686959285956395829362653292868632)) = box12112_17_gram43_run0 := by decide +kernel

private theorem box12112_17_gram43_run : box12112_17_gram41_right.bind (run row12112Orientation.signs 9 0x928686959285956395829362653292868632) = box12112_17_gram43_run0 :=
  box12112_17_gram43_run0_eq

def box12112_17_gram43 : Tree 12 := .close 9 0x928686959285956395829362653292868632
private theorem box12112_17_gram43_checked : box12112_17_gram43.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram41_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram43_run (by decide +kernel)

def box12112_17_gram41 : Tree 12 := .split 14 0x95629271918281328163817365327132613072835382863260322130 3 6 (-90967051027622) box12112_17_gram42 box12112_17_gram43
private theorem box12112_17_gram41_checked : box12112_17_gram41.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram35_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram41_run box12112_17_gram41_left_eq box12112_17_gram41_right_eq box12112_17_gram42_checked box12112_17_gram43_checked

def box12112_17_gram35 : Tree 12 := .split 0 0x0 2 3 (44326308496581) box12112_17_gram36 box12112_17_gram41
private theorem box12112_17_gram35_checked : box12112_17_gram35.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram34_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram35_run box12112_17_gram35_left_eq box12112_17_gram35_right_eq box12112_17_gram36_checked box12112_17_gram41_checked

private def box12112_17_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram34_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_17_gram44_run0 : Option (Grid 12) := box12112_17_gram44_run0Rows.map Grid.ofRows
private theorem box12112_17_gram44_run0_eq : (box12112_17_gram34_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_17_gram44_run0 := by decide +kernel

private theorem box12112_17_gram44_run : box12112_17_gram34_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_17_gram44_run0 :=
  box12112_17_gram44_run0_eq

private def box12112_17_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram44_run0 0 0 2 3 (44326308496581) false).map Grid.toRows)
private def box12112_17_gram44_left : Option (Grid 12) := box12112_17_gram44_leftRows.map Grid.ofRows
private theorem box12112_17_gram44_left_eq : splitChild? row12112Orientation.signs box12112_17_gram44_run0 0 0 2 3 (44326308496581) false = box12112_17_gram44_left := by decide +kernel

private def box12112_17_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram44_run0 0 0 2 3 (44326308496581) true).map Grid.toRows)
private def box12112_17_gram44_right : Option (Grid 12) := box12112_17_gram44_rightRows.map Grid.ofRows
private theorem box12112_17_gram44_right_eq : splitChild? row12112Orientation.signs box12112_17_gram44_run0 0 0 2 3 (44326308496581) true = box12112_17_gram44_right := by decide +kernel

private def box12112_17_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram44_left.bind (run row12112Orientation.signs 26 0x81646483843284314310423140314310421040312180438181326132218081638153513251638632512050628652653261322130))).map Grid.toRows)
private def box12112_17_gram45_run0 : Option (Grid 12) := box12112_17_gram45_run0Rows.map Grid.ofRows
private theorem box12112_17_gram45_run0_eq : (box12112_17_gram44_left.bind (run row12112Orientation.signs 26 0x81646483843284314310423140314310421040312180438181326132218081638153513251638632512050628652653261322130)) = box12112_17_gram45_run0 := by decide +kernel

private theorem box12112_17_gram45_run : box12112_17_gram44_left.bind (run row12112Orientation.signs 26 0x81646483843284314310423140314310421040312180438181326132218081638153513251638632512050628652653261322130) = box12112_17_gram45_run0 :=
  box12112_17_gram45_run0_eq

def box12112_17_gram45 : Tree 12 := .close 26 0x81646483843284314310423140314310421040312180438181326132218081638153513251638632512050628652653261322130
private theorem box12112_17_gram45_checked : box12112_17_gram45.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram44_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram45_run (by decide +kernel)

private def box12112_17_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram44_right.bind (run row12112Orientation.signs 20 0x61949184648291826452843242818431432143104210403143104031653261324381612081322130))).map Grid.toRows)
private def box12112_17_gram46_run0 : Option (Grid 12) := box12112_17_gram46_run0Rows.map Grid.ofRows
private theorem box12112_17_gram46_run0_eq : (box12112_17_gram44_right.bind (run row12112Orientation.signs 20 0x61949184648291826452843242818431432143104210403143104031653261324381612081322130)) = box12112_17_gram46_run0 := by decide +kernel

private theorem box12112_17_gram46_run : box12112_17_gram44_right.bind (run row12112Orientation.signs 20 0x61949184648291826452843242818431432143104210403143104031653261324381612081322130) = box12112_17_gram46_run0 :=
  box12112_17_gram46_run0_eq

def box12112_17_gram46 : Tree 12 := .close 20 0x61949184648291826452843242818431432143104210403143104031653261324381612081322130
private theorem box12112_17_gram46_checked : box12112_17_gram46.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram44_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram46_run (by decide +kernel)

def box12112_17_gram44 : Tree 12 := .split 1 0x4285 2 3 (44326308496581) box12112_17_gram45 box12112_17_gram46
private theorem box12112_17_gram44_checked : box12112_17_gram44.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram34_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram44_run box12112_17_gram44_left_eq box12112_17_gram44_right_eq box12112_17_gram45_checked box12112_17_gram46_checked

def box12112_17_gram34 : Tree 12 := .split 2 0x86736130 2 8 (-91874946153118) box12112_17_gram35 box12112_17_gram44
private theorem box12112_17_gram34_checked : box12112_17_gram34.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram26_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram34_run box12112_17_gram34_left_eq box12112_17_gram34_right_eq box12112_17_gram35_checked box12112_17_gram44_checked

def box12112_17_gram26 : Tree 12 := .split 1 0x6032 3 6 (-102890245320763) box12112_17_gram27 box12112_17_gram34
private theorem box12112_17_gram26_checked : box12112_17_gram26.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram25_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram26_run box12112_17_gram26_left_eq box12112_17_gram26_right_eq box12112_17_gram27_checked box12112_17_gram34_checked

private def box12112_17_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram25_right.bind (run row12112Orientation.signs 9 0x326021307283867372638632653260326320))).map Grid.toRows)
private def box12112_17_gram47_run0 : Option (Grid 12) := box12112_17_gram47_run0Rows.map Grid.ofRows
private theorem box12112_17_gram47_run0_eq : (box12112_17_gram25_right.bind (run row12112Orientation.signs 9 0x326021307283867372638632653260326320)) = box12112_17_gram47_run0 := by decide +kernel

private theorem box12112_17_gram47_run : box12112_17_gram25_right.bind (run row12112Orientation.signs 9 0x326021307283867372638632653260326320) = box12112_17_gram47_run0 :=
  box12112_17_gram47_run0_eq

private def box12112_17_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram47_run0 0 0 2 8 (-91874946153118) false).map Grid.toRows)
private def box12112_17_gram47_left : Option (Grid 12) := box12112_17_gram47_leftRows.map Grid.ofRows
private theorem box12112_17_gram47_left_eq : splitChild? row12112Orientation.signs box12112_17_gram47_run0 0 0 2 8 (-91874946153118) false = box12112_17_gram47_left := by decide +kernel

private def box12112_17_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram47_run0 0 0 2 8 (-91874946153118) true).map Grid.toRows)
private def box12112_17_gram47_right : Option (Grid 12) := box12112_17_gram47_rightRows.map Grid.ofRows
private theorem box12112_17_gram47_right_eq : splitChild? row12112Orientation.signs box12112_17_gram47_run0 0 0 2 8 (-91874946153118) true = box12112_17_gram47_right := by decide +kernel

private def box12112_17_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram47_left.bind (run row12112Orientation.signs 12 0x927692857683956365929582937295629271928672838632))).map Grid.toRows)
private def box12112_17_gram48_run0 : Option (Grid 12) := box12112_17_gram48_run0Rows.map Grid.ofRows
private theorem box12112_17_gram48_run0_eq : (box12112_17_gram47_left.bind (run row12112Orientation.signs 12 0x927692857683956365929582937295629271928672838632)) = box12112_17_gram48_run0 := by decide +kernel

private theorem box12112_17_gram48_run : box12112_17_gram47_left.bind (run row12112Orientation.signs 12 0x927692857683956365929582937295629271928672838632) = box12112_17_gram48_run0 :=
  box12112_17_gram48_run0_eq

def box12112_17_gram48 : Tree 12 := .close 12 0x927692857683956365929582937295629271928672838632
private theorem box12112_17_gram48_checked : box12112_17_gram48.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram47_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram48_run (by decide +kernel)

private theorem box12112_17_gram49_run : box12112_17_gram47_right.bind (run row12112Orientation.signs 0 0x0) = box12112_17_gram47_right :=
  run_from_zero row12112Orientation.signs 0 box12112_17_gram47_right

private def box12112_17_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram47_right 0 0 2 3 (85036711530388) false).map Grid.toRows)
private def box12112_17_gram49_left : Option (Grid 12) := box12112_17_gram49_leftRows.map Grid.ofRows
private theorem box12112_17_gram49_left_eq : splitChild? row12112Orientation.signs box12112_17_gram47_right 0 0 2 3 (85036711530388) false = box12112_17_gram49_left := by decide +kernel

private def box12112_17_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram47_right 0 0 2 3 (85036711530388) true).map Grid.toRows)
private def box12112_17_gram49_right : Option (Grid 12) := box12112_17_gram49_rightRows.map Grid.ofRows
private theorem box12112_17_gram49_right_eq : splitChild? row12112Orientation.signs box12112_17_gram47_right 0 0 2 3 (85036711530388) true = box12112_17_gram49_right := by decide +kernel

private def box12112_17_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram49_left.bind (run row12112Orientation.signs 15 0x928692769285768372839562863282969271728371839182653281322130))).map Grid.toRows)
private def box12112_17_gram50_run0 : Option (Grid 12) := box12112_17_gram50_run0Rows.map Grid.ofRows
private theorem box12112_17_gram50_run0_eq : (box12112_17_gram49_left.bind (run row12112Orientation.signs 15 0x928692769285768372839562863282969271728371839182653281322130)) = box12112_17_gram50_run0 := by decide +kernel

private theorem box12112_17_gram50_run : box12112_17_gram49_left.bind (run row12112Orientation.signs 15 0x928692769285768372839562863282969271728371839182653281322130) = box12112_17_gram50_run0 :=
  box12112_17_gram50_run0_eq

def box12112_17_gram50 : Tree 12 := .close 15 0x928692769285768372839562863282969271728371839182653281322130
private theorem box12112_17_gram50_checked : box12112_17_gram50.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram49_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram50_run (by decide +kernel)

private def box12112_17_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram49_right.bind (run row12112Orientation.signs 11 0x92869276928576837283726395628632653292712130))).map Grid.toRows)
private def box12112_17_gram51_run0 : Option (Grid 12) := box12112_17_gram51_run0Rows.map Grid.ofRows
private theorem box12112_17_gram51_run0_eq : (box12112_17_gram49_right.bind (run row12112Orientation.signs 11 0x92869276928576837283726395628632653292712130)) = box12112_17_gram51_run0 := by decide +kernel

private theorem box12112_17_gram51_run : box12112_17_gram49_right.bind (run row12112Orientation.signs 11 0x92869276928576837283726395628632653292712130) = box12112_17_gram51_run0 :=
  box12112_17_gram51_run0_eq

def box12112_17_gram51 : Tree 12 := .close 11 0x92869276928576837283726395628632653292712130
private theorem box12112_17_gram51_checked : box12112_17_gram51.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram49_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram51_run (by decide +kernel)

def box12112_17_gram49 : Tree 12 := .split 0 0x0 2 3 (85036711530388) box12112_17_gram50 box12112_17_gram51
private theorem box12112_17_gram49_checked : box12112_17_gram49.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram47_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram49_run box12112_17_gram49_left_eq box12112_17_gram49_right_eq box12112_17_gram50_checked box12112_17_gram51_checked

def box12112_17_gram47 : Tree 12 := .split 9 0x326021307283867372638632653260326320 2 8 (-91874946153118) box12112_17_gram48 box12112_17_gram49
private theorem box12112_17_gram47_checked : box12112_17_gram47.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram25_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram47_run box12112_17_gram47_left_eq box12112_17_gram47_right_eq box12112_17_gram48_checked box12112_17_gram49_checked

def box12112_17_gram25 : Tree 12 := .split 0 0x0 2 3 (65878638805472) box12112_17_gram26 box12112_17_gram47
private theorem box12112_17_gram25_checked : box12112_17_gram25.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram24_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram25_run box12112_17_gram25_left_eq box12112_17_gram25_right_eq box12112_17_gram26_checked box12112_17_gram47_checked

private def box12112_17_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram24_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_17_gram52_run0 : Option (Grid 12) := box12112_17_gram52_run0Rows.map Grid.ofRows
private theorem box12112_17_gram52_run0_eq : (box12112_17_gram24_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_17_gram52_run0 := by decide +kernel

private theorem box12112_17_gram52_run : box12112_17_gram24_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_17_gram52_run0 :=
  box12112_17_gram52_run0_eq

private def box12112_17_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram52_run0 0 0 2 3 (65878638805472) false).map Grid.toRows)
private def box12112_17_gram52_left : Option (Grid 12) := box12112_17_gram52_leftRows.map Grid.ofRows
private theorem box12112_17_gram52_left_eq : splitChild? row12112Orientation.signs box12112_17_gram52_run0 0 0 2 3 (65878638805472) false = box12112_17_gram52_left := by decide +kernel

private def box12112_17_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram52_run0 0 0 2 3 (65878638805472) true).map Grid.toRows)
private def box12112_17_gram52_right : Option (Grid 12) := box12112_17_gram52_rightRows.map Grid.ofRows
private theorem box12112_17_gram52_right_eq : splitChild? row12112Orientation.signs box12112_17_gram52_run0 0 0 2 3 (65878638805472) true = box12112_17_gram52_right := by decide +kernel

private theorem box12112_17_gram53_run : box12112_17_gram52_left.bind (run row12112Orientation.signs 0 0x0) = box12112_17_gram52_left :=
  run_from_zero row12112Orientation.signs 0 box12112_17_gram52_left

private def box12112_17_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram52_left 0 0 3 6 (-102890245320763) false).map Grid.toRows)
private def box12112_17_gram53_left : Option (Grid 12) := box12112_17_gram53_leftRows.map Grid.ofRows
private theorem box12112_17_gram53_left_eq : splitChild? row12112Orientation.signs box12112_17_gram52_left 0 0 3 6 (-102890245320763) false = box12112_17_gram53_left := by decide +kernel

private def box12112_17_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram52_left 0 0 3 6 (-102890245320763) true).map Grid.toRows)
private def box12112_17_gram53_right : Option (Grid 12) := box12112_17_gram53_rightRows.map Grid.ofRows
private theorem box12112_17_gram53_right_eq : splitChild? row12112Orientation.signs box12112_17_gram52_left 0 0 3 6 (-102890245320763) true = box12112_17_gram53_right := by decide +kernel

private theorem box12112_17_gram54_run : box12112_17_gram53_left.bind (run row12112Orientation.signs 0 0x0) = box12112_17_gram53_left :=
  run_from_zero row12112Orientation.signs 0 box12112_17_gram53_left

private def box12112_17_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram53_left 0 0 2 8 (-45807634176166) false).map Grid.toRows)
private def box12112_17_gram54_left : Option (Grid 12) := box12112_17_gram54_leftRows.map Grid.ofRows
private theorem box12112_17_gram54_left_eq : splitChild? row12112Orientation.signs box12112_17_gram53_left 0 0 2 8 (-45807634176166) false = box12112_17_gram54_left := by decide +kernel

private def box12112_17_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram53_left 0 0 2 8 (-45807634176166) true).map Grid.toRows)
private def box12112_17_gram54_right : Option (Grid 12) := box12112_17_gram54_rightRows.map Grid.ofRows
private theorem box12112_17_gram54_right_eq : splitChild? row12112Orientation.signs box12112_17_gram53_left 0 0 2 8 (-45807634176166) true = box12112_17_gram54_right := by decide +kernel

private theorem box12112_17_gram55_run : box12112_17_gram54_left.bind (run row12112Orientation.signs 0 0x0) = box12112_17_gram54_left :=
  run_from_zero row12112Orientation.signs 0 box12112_17_gram54_left

private def box12112_17_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram54_left 0 0 2 3 (44326308496581) false).map Grid.toRows)
private def box12112_17_gram55_left : Option (Grid 12) := box12112_17_gram55_leftRows.map Grid.ofRows
private theorem box12112_17_gram55_left_eq : splitChild? row12112Orientation.signs box12112_17_gram54_left 0 0 2 3 (44326308496581) false = box12112_17_gram55_left := by decide +kernel

private def box12112_17_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram54_left 0 0 2 3 (44326308496581) true).map Grid.toRows)
private def box12112_17_gram55_right : Option (Grid 12) := box12112_17_gram55_rightRows.map Grid.ofRows
private theorem box12112_17_gram55_right_eq : splitChild? row12112Orientation.signs box12112_17_gram54_left 0 0 2 3 (44326308496581) true = box12112_17_gram55_right := by decide +kernel

private def box12112_17_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram55_left.bind (run row12112Orientation.signs 18 0x843184214321218042989283807393628132703292712180928672838652653281322130))).map Grid.toRows)
private def box12112_17_gram56_run0 : Option (Grid 12) := box12112_17_gram56_run0Rows.map Grid.ofRows
private theorem box12112_17_gram56_run0_eq : (box12112_17_gram55_left.bind (run row12112Orientation.signs 18 0x843184214321218042989283807393628132703292712180928672838652653281322130)) = box12112_17_gram56_run0 := by decide +kernel

private theorem box12112_17_gram56_run : box12112_17_gram55_left.bind (run row12112Orientation.signs 18 0x843184214321218042989283807393628132703292712180928672838652653281322130) = box12112_17_gram56_run0 :=
  box12112_17_gram56_run0_eq

def box12112_17_gram56 : Tree 12 := .close 18 0x843184214321218042989283807393628132703292712180928672838652653281322130
private theorem box12112_17_gram56_checked : box12112_17_gram56.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram55_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram56_run (by decide +kernel)

private def box12112_17_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram55_right.bind (run row12112Orientation.signs 6 0x843184214321421081322130))).map Grid.toRows)
private def box12112_17_gram57_run0 : Option (Grid 12) := box12112_17_gram57_run0Rows.map Grid.ofRows
private theorem box12112_17_gram57_run0_eq : (box12112_17_gram55_right.bind (run row12112Orientation.signs 6 0x843184214321421081322130)) = box12112_17_gram57_run0 := by decide +kernel

private theorem box12112_17_gram57_run : box12112_17_gram55_right.bind (run row12112Orientation.signs 6 0x843184214321421081322130) = box12112_17_gram57_run0 :=
  box12112_17_gram57_run0_eq

def box12112_17_gram57 : Tree 12 := .close 6 0x843184214321421081322130
private theorem box12112_17_gram57_checked : box12112_17_gram57.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram55_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram57_run (by decide +kernel)

def box12112_17_gram55 : Tree 12 := .split 0 0x0 2 3 (44326308496581) box12112_17_gram56 box12112_17_gram57
private theorem box12112_17_gram55_checked : box12112_17_gram55.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram54_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram55_run box12112_17_gram55_left_eq box12112_17_gram55_right_eq box12112_17_gram56_checked box12112_17_gram57_checked

private def box12112_17_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram54_right.bind (run row12112Orientation.signs 7 0x4298928393757583758272835382))).map Grid.toRows)
private def box12112_17_gram58_run0 : Option (Grid 12) := box12112_17_gram58_run0Rows.map Grid.ofRows
private theorem box12112_17_gram58_run0_eq : (box12112_17_gram54_right.bind (run row12112Orientation.signs 7 0x4298928393757583758272835382)) = box12112_17_gram58_run0 := by decide +kernel

private theorem box12112_17_gram58_run : box12112_17_gram54_right.bind (run row12112Orientation.signs 7 0x4298928393757583758272835382) = box12112_17_gram58_run0 :=
  box12112_17_gram58_run0_eq

private def box12112_17_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram58_run0 0 0 2 3 (44326308496581) false).map Grid.toRows)
private def box12112_17_gram58_left : Option (Grid 12) := box12112_17_gram58_leftRows.map Grid.ofRows
private theorem box12112_17_gram58_left_eq : splitChild? row12112Orientation.signs box12112_17_gram58_run0 0 0 2 3 (44326308496581) false = box12112_17_gram58_left := by decide +kernel

private def box12112_17_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram58_run0 0 0 2 3 (44326308496581) true).map Grid.toRows)
private def box12112_17_gram58_right : Option (Grid 12) := box12112_17_gram58_rightRows.map Grid.ofRows
private theorem box12112_17_gram58_right_eq : splitChild? row12112Orientation.signs box12112_17_gram58_run0 0 0 2 3 (44326308496581) true = box12112_17_gram58_right := by decide +kernel

private def box12112_17_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram58_left.bind (run row12112Orientation.signs 12 0x843184214321213032b7b296928692837283936281322130))).map Grid.toRows)
private def box12112_17_gram59_run0 : Option (Grid 12) := box12112_17_gram59_run0Rows.map Grid.ofRows
private theorem box12112_17_gram59_run0_eq : (box12112_17_gram58_left.bind (run row12112Orientation.signs 12 0x843184214321213032b7b296928692837283936281322130)) = box12112_17_gram59_run0 := by decide +kernel

private theorem box12112_17_gram59_run : box12112_17_gram58_left.bind (run row12112Orientation.signs 12 0x843184214321213032b7b296928692837283936281322130) = box12112_17_gram59_run0 :=
  box12112_17_gram59_run0_eq

def box12112_17_gram59 : Tree 12 := .close 12 0x843184214321213032b7b296928692837283936281322130
private theorem box12112_17_gram59_checked : box12112_17_gram59.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram58_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram59_run (by decide +kernel)

private def box12112_17_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram58_right.bind (run row12112Orientation.signs 5 0x81438432813243212130))).map Grid.toRows)
private def box12112_17_gram60_run0 : Option (Grid 12) := box12112_17_gram60_run0Rows.map Grid.ofRows
private theorem box12112_17_gram60_run0_eq : (box12112_17_gram58_right.bind (run row12112Orientation.signs 5 0x81438432813243212130)) = box12112_17_gram60_run0 := by decide +kernel

private theorem box12112_17_gram60_run : box12112_17_gram58_right.bind (run row12112Orientation.signs 5 0x81438432813243212130) = box12112_17_gram60_run0 :=
  box12112_17_gram60_run0_eq

def box12112_17_gram60 : Tree 12 := .close 5 0x81438432813243212130
private theorem box12112_17_gram60_checked : box12112_17_gram60.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram58_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram60_run (by decide +kernel)

def box12112_17_gram58 : Tree 12 := .split 7 0x4298928393757583758272835382 2 3 (44326308496581) box12112_17_gram59 box12112_17_gram60
private theorem box12112_17_gram58_checked : box12112_17_gram58.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram54_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram58_run box12112_17_gram58_left_eq box12112_17_gram58_right_eq box12112_17_gram59_checked box12112_17_gram60_checked

def box12112_17_gram54 : Tree 12 := .split 0 0x0 2 8 (-45807634176166) box12112_17_gram55 box12112_17_gram58
private theorem box12112_17_gram54_checked : box12112_17_gram54.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram53_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram54_run box12112_17_gram54_left_eq box12112_17_gram54_right_eq box12112_17_gram55_checked box12112_17_gram58_checked

private def box12112_17_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram53_right.bind (run row12112Orientation.signs 1 0x6532))).map Grid.toRows)
private def box12112_17_gram61_run0 : Option (Grid 12) := box12112_17_gram61_run0Rows.map Grid.ofRows
private theorem box12112_17_gram61_run0_eq : (box12112_17_gram53_right.bind (run row12112Orientation.signs 1 0x6532)) = box12112_17_gram61_run0 := by decide +kernel

private theorem box12112_17_gram61_run : box12112_17_gram53_right.bind (run row12112Orientation.signs 1 0x6532) = box12112_17_gram61_run0 :=
  box12112_17_gram61_run0_eq

private def box12112_17_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram61_run0 0 0 2 8 (-45807634176166) false).map Grid.toRows)
private def box12112_17_gram61_left : Option (Grid 12) := box12112_17_gram61_leftRows.map Grid.ofRows
private theorem box12112_17_gram61_left_eq : splitChild? row12112Orientation.signs box12112_17_gram61_run0 0 0 2 8 (-45807634176166) false = box12112_17_gram61_left := by decide +kernel

private def box12112_17_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram61_run0 0 0 2 8 (-45807634176166) true).map Grid.toRows)
private def box12112_17_gram61_right : Option (Grid 12) := box12112_17_gram61_rightRows.map Grid.ofRows
private theorem box12112_17_gram61_right_eq : splitChild? row12112Orientation.signs box12112_17_gram61_run0 0 0 2 8 (-45807634176166) true = box12112_17_gram61_right := by decide +kernel

private def box12112_17_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram61_left.bind (run row12112Orientation.signs 1 0x8652))).map Grid.toRows)
private def box12112_17_gram62_run0 : Option (Grid 12) := box12112_17_gram62_run0Rows.map Grid.ofRows
private theorem box12112_17_gram62_run0_eq : (box12112_17_gram61_left.bind (run row12112Orientation.signs 1 0x8652)) = box12112_17_gram62_run0 := by decide +kernel

private theorem box12112_17_gram62_run : box12112_17_gram61_left.bind (run row12112Orientation.signs 1 0x8652) = box12112_17_gram62_run0 :=
  box12112_17_gram62_run0_eq

private def box12112_17_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram62_run0 0 0 2 3 (44326308496581) false).map Grid.toRows)
private def box12112_17_gram62_left : Option (Grid 12) := box12112_17_gram62_leftRows.map Grid.ofRows
private theorem box12112_17_gram62_left_eq : splitChild? row12112Orientation.signs box12112_17_gram62_run0 0 0 2 3 (44326308496581) false = box12112_17_gram62_left := by decide +kernel

private def box12112_17_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram62_run0 0 0 2 3 (44326308496581) true).map Grid.toRows)
private def box12112_17_gram62_right : Option (Grid 12) := box12112_17_gram62_rightRows.map Grid.ofRows
private theorem box12112_17_gram62_right_eq : splitChild? row12112Orientation.signs box12112_17_gram62_run0 0 0 2 3 (44326308496581) true = box12112_17_gram62_right := by decide +kernel

private def box12112_17_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram62_left.bind (run row12112Orientation.signs 13 0x4321429842859283438184212180429893869286863281322130))).map Grid.toRows)
private def box12112_17_gram63_run0 : Option (Grid 12) := box12112_17_gram63_run0Rows.map Grid.ofRows
private theorem box12112_17_gram63_run0_eq : (box12112_17_gram62_left.bind (run row12112Orientation.signs 13 0x4321429842859283438184212180429893869286863281322130)) = box12112_17_gram63_run0 := by decide +kernel

private theorem box12112_17_gram63_run : box12112_17_gram62_left.bind (run row12112Orientation.signs 13 0x4321429842859283438184212180429893869286863281322130) = box12112_17_gram63_run0 :=
  box12112_17_gram63_run0_eq

def box12112_17_gram63 : Tree 12 := .close 13 0x4321429842859283438184212180429893869286863281322130
private theorem box12112_17_gram63_checked : box12112_17_gram63.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram62_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram63_run (by decide +kernel)

private def box12112_17_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram62_right.bind (run row12112Orientation.signs 6 0x843184214321421081322130))).map Grid.toRows)
private def box12112_17_gram64_run0 : Option (Grid 12) := box12112_17_gram64_run0Rows.map Grid.ofRows
private theorem box12112_17_gram64_run0_eq : (box12112_17_gram62_right.bind (run row12112Orientation.signs 6 0x843184214321421081322130)) = box12112_17_gram64_run0 := by decide +kernel

private theorem box12112_17_gram64_run : box12112_17_gram62_right.bind (run row12112Orientation.signs 6 0x843184214321421081322130) = box12112_17_gram64_run0 :=
  box12112_17_gram64_run0_eq

def box12112_17_gram64 : Tree 12 := .close 6 0x843184214321421081322130
private theorem box12112_17_gram64_checked : box12112_17_gram64.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram62_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram64_run (by decide +kernel)

def box12112_17_gram62 : Tree 12 := .split 1 0x8652 2 3 (44326308496581) box12112_17_gram63 box12112_17_gram64
private theorem box12112_17_gram62_checked : box12112_17_gram62.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram61_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram62_run box12112_17_gram62_left_eq box12112_17_gram62_right_eq box12112_17_gram63_checked box12112_17_gram64_checked

private def box12112_17_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram61_right.bind (run row12112Orientation.signs 21 0x843184214321218081324298819392839183938293629283928693757562863242857683728395828652))).map Grid.toRows)
private def box12112_17_gram65_run0 : Option (Grid 12) := box12112_17_gram65_run0Rows.map Grid.ofRows
private theorem box12112_17_gram65_run0_eq : (box12112_17_gram61_right.bind (run row12112Orientation.signs 21 0x843184214321218081324298819392839183938293629283928693757562863242857683728395828652)) = box12112_17_gram65_run0 := by decide +kernel

private theorem box12112_17_gram65_run : box12112_17_gram61_right.bind (run row12112Orientation.signs 21 0x843184214321218081324298819392839183938293629283928693757562863242857683728395828652) = box12112_17_gram65_run0 :=
  box12112_17_gram65_run0_eq

def box12112_17_gram65 : Tree 12 := .close 21 0x843184214321218081324298819392839183938293629283928693757562863242857683728395828652
private theorem box12112_17_gram65_checked : box12112_17_gram65.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram61_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram65_run (by decide +kernel)

def box12112_17_gram61 : Tree 12 := .split 1 0x6532 2 8 (-45807634176166) box12112_17_gram62 box12112_17_gram65
private theorem box12112_17_gram61_checked : box12112_17_gram61.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram53_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram61_run box12112_17_gram61_left_eq box12112_17_gram61_right_eq box12112_17_gram62_checked box12112_17_gram65_checked

def box12112_17_gram53 : Tree 12 := .split 0 0x0 3 6 (-102890245320763) box12112_17_gram54 box12112_17_gram61
private theorem box12112_17_gram53_checked : box12112_17_gram53.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram52_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram53_run box12112_17_gram53_left_eq box12112_17_gram53_right_eq box12112_17_gram54_checked box12112_17_gram61_checked

private def box12112_17_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram52_right.bind (run row12112Orientation.signs 6 0x421032602130603232606032))).map Grid.toRows)
private def box12112_17_gram66_run0 : Option (Grid 12) := box12112_17_gram66_run0Rows.map Grid.ofRows
private theorem box12112_17_gram66_run0_eq : (box12112_17_gram52_right.bind (run row12112Orientation.signs 6 0x421032602130603232606032)) = box12112_17_gram66_run0 := by decide +kernel

private theorem box12112_17_gram66_run : box12112_17_gram52_right.bind (run row12112Orientation.signs 6 0x421032602130603232606032) = box12112_17_gram66_run0 :=
  box12112_17_gram66_run0_eq

private def box12112_17_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram66_run0 0 0 2 8 (-45807634176166) false).map Grid.toRows)
private def box12112_17_gram66_left : Option (Grid 12) := box12112_17_gram66_leftRows.map Grid.ofRows
private theorem box12112_17_gram66_left_eq : splitChild? row12112Orientation.signs box12112_17_gram66_run0 0 0 2 8 (-45807634176166) false = box12112_17_gram66_left := by decide +kernel

private def box12112_17_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_17_gram66_run0 0 0 2 8 (-45807634176166) true).map Grid.toRows)
private def box12112_17_gram66_right : Option (Grid 12) := box12112_17_gram66_rightRows.map Grid.ofRows
private theorem box12112_17_gram66_right_eq : splitChild? row12112Orientation.signs box12112_17_gram66_run0 0 0 2 8 (-45807634176166) true = box12112_17_gram66_right := by decide +kernel

private def box12112_17_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram66_left.bind (run row12112Orientation.signs 6 0x304140214285438184218132))).map Grid.toRows)
private def box12112_17_gram67_run0 : Option (Grid 12) := box12112_17_gram67_run0Rows.map Grid.ofRows
private theorem box12112_17_gram67_run0_eq : (box12112_17_gram66_left.bind (run row12112Orientation.signs 6 0x304140214285438184218132)) = box12112_17_gram67_run0 := by decide +kernel

private theorem box12112_17_gram67_run : box12112_17_gram66_left.bind (run row12112Orientation.signs 6 0x304140214285438184218132) = box12112_17_gram67_run0 :=
  box12112_17_gram67_run0_eq

def box12112_17_gram67 : Tree 12 := .close 6 0x304140214285438184218132
private theorem box12112_17_gram67_checked : box12112_17_gram67.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram66_left = true :=
  Tree.checkToFrom_close_eq box12112_17_gram67_run (by decide +kernel)

private def box12112_17_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_17_gram66_right.bind (run row12112Orientation.signs 8 0x80418431403184214321402142858132))).map Grid.toRows)
private def box12112_17_gram68_run0 : Option (Grid 12) := box12112_17_gram68_run0Rows.map Grid.ofRows
private theorem box12112_17_gram68_run0_eq : (box12112_17_gram66_right.bind (run row12112Orientation.signs 8 0x80418431403184214321402142858132)) = box12112_17_gram68_run0 := by decide +kernel

private theorem box12112_17_gram68_run : box12112_17_gram66_right.bind (run row12112Orientation.signs 8 0x80418431403184214321402142858132) = box12112_17_gram68_run0 :=
  box12112_17_gram68_run0_eq

def box12112_17_gram68 : Tree 12 := .close 8 0x80418431403184214321402142858132
private theorem box12112_17_gram68_checked : box12112_17_gram68.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram66_right = true :=
  Tree.checkToFrom_close_eq box12112_17_gram68_run (by decide +kernel)

def box12112_17_gram66 : Tree 12 := .split 6 0x421032602130603232606032 2 8 (-45807634176166) box12112_17_gram67 box12112_17_gram68
private theorem box12112_17_gram66_checked : box12112_17_gram66.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram52_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram66_run box12112_17_gram66_left_eq box12112_17_gram66_right_eq box12112_17_gram67_checked box12112_17_gram68_checked

def box12112_17_gram52 : Tree 12 := .split 1 0x4285 2 3 (65878638805472) box12112_17_gram53 box12112_17_gram66
private theorem box12112_17_gram52_checked : box12112_17_gram52.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram24_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram52_run box12112_17_gram52_left_eq box12112_17_gram52_right_eq box12112_17_gram53_checked box12112_17_gram66_checked

def box12112_17_gram24 : Tree 12 := .split 1 0x7263 2 8 (-68841290164642) box12112_17_gram25 box12112_17_gram52
private theorem box12112_17_gram24_checked : box12112_17_gram24.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram18_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram24_run box12112_17_gram24_left_eq box12112_17_gram24_right_eq box12112_17_gram25_checked box12112_17_gram52_checked

def box12112_17_gram18 : Tree 12 := .split 0 0x0 3 6 (-126736633907045) box12112_17_gram19 box12112_17_gram24
private theorem box12112_17_gram18_checked : box12112_17_gram18.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram2_right = true :=
  Tree.checkToFrom_split_eq box12112_17_gram18_run box12112_17_gram18_left_eq box12112_17_gram18_right_eq box12112_17_gram19_checked box12112_17_gram24_checked

def box12112_17_gram2 : Tree 12 := .split 4 0x3260213060323260 2 8 (-114908602141593) box12112_17_gram3 box12112_17_gram18
theorem box12112_17_gram2_checked : box12112_17_gram2.checkToFrom row12112Orientation.signs (fun _ => false) box12112_17_gram1_left = true :=
  Tree.checkToFrom_split_eq box12112_17_gram2_run box12112_17_gram2_left_eq box12112_17_gram2_right_eq box12112_17_gram3_checked box12112_17_gram18_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
