module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27929Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27929Box12.Bounds

/-! # Gram checks for row 27929 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27929_12_gram2_run : box27929_12_gram1_left.bind (run row27929Orientation.signs 0 0x0) = box27929_12_gram1_left :=
  run_from_zero row27929Orientation.signs 0 box27929_12_gram1_left

private def box27929_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_12_gram1_left 0 0 3 7 (76002818065444) false).map Grid.toRows)
private def box27929_12_gram2_left : Option (Grid 12) := box27929_12_gram2_leftRows.map Grid.ofRows
private theorem box27929_12_gram2_left_eq : splitChild? row27929Orientation.signs box27929_12_gram1_left 0 0 3 7 (76002818065444) false = box27929_12_gram2_left := by decide +kernel

private def box27929_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_12_gram1_left 0 0 3 7 (76002818065444) true).map Grid.toRows)
private def box27929_12_gram2_right : Option (Grid 12) := box27929_12_gram2_rightRows.map Grid.ofRows
private theorem box27929_12_gram2_right_eq : splitChild? row27929Orientation.signs box27929_12_gram1_left 0 0 3 7 (76002818065444) true = box27929_12_gram2_right := by decide +kernel

private theorem box27929_12_gram3_run : box27929_12_gram2_left.bind (run row27929Orientation.signs 0 0x0) = box27929_12_gram2_left :=
  run_from_zero row27929Orientation.signs 0 box27929_12_gram2_left

private def box27929_12_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_12_gram2_left 0 0 0 7 (67388604715689) false).map Grid.toRows)
private def box27929_12_gram3_left : Option (Grid 12) := box27929_12_gram3_leftRows.map Grid.ofRows
private theorem box27929_12_gram3_left_eq : splitChild? row27929Orientation.signs box27929_12_gram2_left 0 0 0 7 (67388604715689) false = box27929_12_gram3_left := by decide +kernel

private def box27929_12_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_12_gram2_left 0 0 0 7 (67388604715689) true).map Grid.toRows)
private def box27929_12_gram3_right : Option (Grid 12) := box27929_12_gram3_rightRows.map Grid.ofRows
private theorem box27929_12_gram3_right_eq : splitChild? row27929Orientation.signs box27929_12_gram2_left 0 0 0 7 (67388604715689) true = box27929_12_gram3_right := by decide +kernel

private def box27929_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_12_gram3_left.bind (run row27929Orientation.signs 32 0x64a994a661747681321064a994a6617464a994a661327681532121309510321064a994a62130321064a994a65073213064a994a675b3321064a886219470213064a96173907352638271947032707130))).map Grid.toRows)
private def box27929_12_gram4_run0 : Option (Grid 12) := box27929_12_gram4_run0Rows.map Grid.ofRows
private theorem box27929_12_gram4_run0_eq : (box27929_12_gram3_left.bind (run row27929Orientation.signs 32 0x64a994a661747681321064a994a6617464a994a661327681532121309510321064a994a62130321064a994a65073213064a994a675b3321064a886219470213064a96173907352638271947032707130)) = box27929_12_gram4_run0 := by decide +kernel

private def box27929_12_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_12_gram4_run0.bind (run row27929Orientation.signs 8 0x64a994a661747681321064a994a66174))).map Grid.toRows)
private def box27929_12_gram4_run32 : Option (Grid 12) := box27929_12_gram4_run32Rows.map Grid.ofRows
private theorem box27929_12_gram4_run32_eq : (box27929_12_gram4_run0.bind (run row27929Orientation.signs 8 0x64a994a661747681321064a994a66174)) = box27929_12_gram4_run32 := by decide +kernel

private theorem box27929_12_gram4_run : box27929_12_gram3_left.bind (run row27929Orientation.signs 40 0x64a994a661747681321064a994a6617464a994a661327681532121309510321064a994a62130321064a994a65073213064a994a675b3321064a886219470213064a96173907352638271947032707130) = box27929_12_gram4_run32 :=
  run_from_eq row27929Orientation.signs 32 8 0x64a994a661747681321064a994a6617464a994a661327681532121309510321064a994a62130321064a994a65073213064a994a675b3321064a886219470213064a96173907352638271947032707130 box27929_12_gram4_run0_eq (box27929_12_gram4_run32_eq)

private def box27929_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_12_gram4_run32 0 0 3 7 (53843290103756) false).map Grid.toRows)
private def box27929_12_gram4_left : Option (Grid 12) := box27929_12_gram4_leftRows.map Grid.ofRows
private theorem box27929_12_gram4_left_eq : splitChild? row27929Orientation.signs box27929_12_gram4_run32 0 0 3 7 (53843290103756) false = box27929_12_gram4_left := by decide +kernel

private def box27929_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_12_gram4_run32 0 0 3 7 (53843290103756) true).map Grid.toRows)
private def box27929_12_gram4_right : Option (Grid 12) := box27929_12_gram4_rightRows.map Grid.ofRows
private theorem box27929_12_gram4_right_eq : splitChild? row27929Orientation.signs box27929_12_gram4_run32 0 0 3 7 (53843290103756) true = box27929_12_gram4_right := by decide +kernel

private def box27929_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_12_gram4_left.bind (run row27929Orientation.signs 26 0x21656174764064a9528794a6648585a4607376815471826175418621947054a885b7a596617475b3957390737681827175317130))).map Grid.toRows)
private def box27929_12_gram5_run0 : Option (Grid 12) := box27929_12_gram5_run0Rows.map Grid.ofRows
private theorem box27929_12_gram5_run0_eq : (box27929_12_gram4_left.bind (run row27929Orientation.signs 26 0x21656174764064a9528794a6648585a4607376815471826175418621947054a885b7a596617475b3957390737681827175317130)) = box27929_12_gram5_run0 := by decide +kernel

private theorem box27929_12_gram5_run : box27929_12_gram4_left.bind (run row27929Orientation.signs 26 0x21656174764064a9528794a6648585a4607376815471826175418621947054a885b7a596617475b3957390737681827175317130) = box27929_12_gram5_run0 :=
  box27929_12_gram5_run0_eq

def box27929_12_gram5 : Tree 12 := .close 26 0x21656174764064a9528794a6648585a4607376815471826175418621947054a885b7a596617475b3957390737681827175317130
private theorem box27929_12_gram5_checked : box27929_12_gram5.checkToFrom row27929Orientation.signs (fun _ => false) box27929_12_gram4_left = true :=
  Tree.checkToFrom_close_eq box27929_12_gram5_run (by decide +kernel)

private def box27929_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_12_gram4_right.bind (run row27929Orientation.signs 28 0x32102165617476b352b3b673b65376326321532132707130213064a9b387b28794a661748273526376326132703282716321532132707130))).map Grid.toRows)
private def box27929_12_gram6_run0 : Option (Grid 12) := box27929_12_gram6_run0Rows.map Grid.ofRows
private theorem box27929_12_gram6_run0_eq : (box27929_12_gram4_right.bind (run row27929Orientation.signs 28 0x32102165617476b352b3b673b65376326321532132707130213064a9b387b28794a661748273526376326132703282716321532132707130)) = box27929_12_gram6_run0 := by decide +kernel

private theorem box27929_12_gram6_run : box27929_12_gram4_right.bind (run row27929Orientation.signs 28 0x32102165617476b352b3b673b65376326321532132707130213064a9b387b28794a661748273526376326132703282716321532132707130) = box27929_12_gram6_run0 :=
  box27929_12_gram6_run0_eq

def box27929_12_gram6 : Tree 12 := .close 28 0x32102165617476b352b3b673b65376326321532132707130213064a9b387b28794a661748273526376326132703282716321532132707130
private theorem box27929_12_gram6_checked : box27929_12_gram6.checkToFrom row27929Orientation.signs (fun _ => false) box27929_12_gram4_right = true :=
  Tree.checkToFrom_close_eq box27929_12_gram6_run (by decide +kernel)

def box27929_12_gram4 : Tree 12 := .split 40 0x64a994a661747681321064a994a6617464a994a661327681532121309510321064a994a62130321064a994a65073213064a994a675b3321064a886219470213064a96173907352638271947032707130 3 7 (53843290103756) box27929_12_gram5 box27929_12_gram6
private theorem box27929_12_gram4_checked : box27929_12_gram4.checkToFrom row27929Orientation.signs (fun _ => false) box27929_12_gram3_left = true :=
  Tree.checkToFrom_split_eq box27929_12_gram4_run box27929_12_gram4_left_eq box27929_12_gram4_right_eq box27929_12_gram5_checked box27929_12_gram6_checked

private theorem box27929_12_gram7_run : box27929_12_gram3_right.bind (run row27929Orientation.signs 0 0x0) = box27929_12_gram3_right :=
  run_from_zero row27929Orientation.signs 0 box27929_12_gram3_right

private def box27929_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_12_gram3_right 0 0 3 7 (53843290103756) false).map Grid.toRows)
private def box27929_12_gram7_left : Option (Grid 12) := box27929_12_gram7_leftRows.map Grid.ofRows
private theorem box27929_12_gram7_left_eq : splitChild? row27929Orientation.signs box27929_12_gram3_right 0 0 3 7 (53843290103756) false = box27929_12_gram7_left := by decide +kernel

private def box27929_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_12_gram3_right 0 0 3 7 (53843290103756) true).map Grid.toRows)
private def box27929_12_gram7_right : Option (Grid 12) := box27929_12_gram7_rightRows.map Grid.ofRows
private theorem box27929_12_gram7_right_eq : splitChild? row27929Orientation.signs box27929_12_gram3_right 0 0 3 7 (53843290103756) true = box27929_12_gram7_right := by decide +kernel

private def box27929_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_12_gram7_left.bind (run row27929Orientation.signs 6 0xa59695109573507375b39073))).map Grid.toRows)
private def box27929_12_gram8_run0 : Option (Grid 12) := box27929_12_gram8_run0Rows.map Grid.ofRows
private theorem box27929_12_gram8_run0_eq : (box27929_12_gram7_left.bind (run row27929Orientation.signs 6 0xa59695109573507375b39073)) = box27929_12_gram8_run0 := by decide +kernel

private theorem box27929_12_gram8_run : box27929_12_gram7_left.bind (run row27929Orientation.signs 6 0xa59695109573507375b39073) = box27929_12_gram8_run0 :=
  box27929_12_gram8_run0_eq

private def box27929_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_12_gram8_run0 0 0 0 7 (82505217188110) false).map Grid.toRows)
private def box27929_12_gram8_left : Option (Grid 12) := box27929_12_gram8_leftRows.map Grid.ofRows
private theorem box27929_12_gram8_left_eq : splitChild? row27929Orientation.signs box27929_12_gram8_run0 0 0 0 7 (82505217188110) false = box27929_12_gram8_left := by decide +kernel

private def box27929_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_12_gram8_run0 0 0 0 7 (82505217188110) true).map Grid.toRows)
private def box27929_12_gram8_right : Option (Grid 12) := box27929_12_gram8_rightRows.map Grid.ofRows
private theorem box27929_12_gram8_right_eq : splitChild? row27929Orientation.signs box27929_12_gram8_run0 0 0 0 7 (82505217188110) true = box27929_12_gram8_right := by decide +kernel

private def box27929_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_12_gram8_left.bind (run row27929Orientation.signs 12 0x71a5a174a754a741754154a8a785a18585a4857154717130))).map Grid.toRows)
private def box27929_12_gram9_run0 : Option (Grid 12) := box27929_12_gram9_run0Rows.map Grid.ofRows
private theorem box27929_12_gram9_run0_eq : (box27929_12_gram8_left.bind (run row27929Orientation.signs 12 0x71a5a174a754a741754154a8a785a18585a4857154717130)) = box27929_12_gram9_run0 := by decide +kernel

private theorem box27929_12_gram9_run : box27929_12_gram8_left.bind (run row27929Orientation.signs 12 0x71a5a174a754a741754154a8a785a18585a4857154717130) = box27929_12_gram9_run0 :=
  box27929_12_gram9_run0_eq

def box27929_12_gram9 : Tree 12 := .close 12 0x71a5a174a754a741754154a8a785a18585a4857154717130
private theorem box27929_12_gram9_checked : box27929_12_gram9.checkToFrom row27929Orientation.signs (fun _ => false) box27929_12_gram8_left = true :=
  Tree.checkToFrom_close_eq box27929_12_gram9_run (by decide +kernel)

private theorem box27929_12_gram10_run : box27929_12_gram8_right.bind (run row27929Orientation.signs 0 0x0) = box27929_12_gram8_right :=
  run_from_zero row27929Orientation.signs 0 box27929_12_gram8_right

private def box27929_12_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_12_gram8_right 0 0 3 7 (42763526122912) false).map Grid.toRows)
private def box27929_12_gram10_left : Option (Grid 12) := box27929_12_gram10_leftRows.map Grid.ofRows
private theorem box27929_12_gram10_left_eq : splitChild? row27929Orientation.signs box27929_12_gram8_right 0 0 3 7 (42763526122912) false = box27929_12_gram10_left := by decide +kernel

private def box27929_12_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_12_gram8_right 0 0 3 7 (42763526122912) true).map Grid.toRows)
private def box27929_12_gram10_right : Option (Grid 12) := box27929_12_gram10_rightRows.map Grid.ofRows
private theorem box27929_12_gram10_right_eq : splitChild? row27929Orientation.signs box27929_12_gram8_right 0 0 3 7 (42763526122912) true = box27929_12_gram10_right := by decide +kernel

private def box27929_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_12_gram10_left.bind (run row27929Orientation.signs 14 0x71a5a175a174a754a793754154a8a596a78585a49573857354717130))).map Grid.toRows)
private def box27929_12_gram11_run0 : Option (Grid 12) := box27929_12_gram11_run0Rows.map Grid.ofRows
private theorem box27929_12_gram11_run0_eq : (box27929_12_gram10_left.bind (run row27929Orientation.signs 14 0x71a5a175a174a754a793754154a8a596a78585a49573857354717130)) = box27929_12_gram11_run0 := by decide +kernel

private theorem box27929_12_gram11_run : box27929_12_gram10_left.bind (run row27929Orientation.signs 14 0x71a5a175a174a754a793754154a8a596a78585a49573857354717130) = box27929_12_gram11_run0 :=
  box27929_12_gram11_run0_eq

def box27929_12_gram11 : Tree 12 := .close 14 0x71a5a175a174a754a793754154a8a596a78585a49573857354717130
private theorem box27929_12_gram11_checked : box27929_12_gram11.checkToFrom row27929Orientation.signs (fun _ => false) box27929_12_gram10_left = true :=
  Tree.checkToFrom_close_eq box27929_12_gram11_run (by decide +kernel)

private def box27929_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_12_gram10_right.bind (run row27929Orientation.signs 23 0x7031731071a5a785a17585a4a174a75475b3a793547154a8b387a796a59675b39783957376328571537132707130))).map Grid.toRows)
private def box27929_12_gram12_run0 : Option (Grid 12) := box27929_12_gram12_run0Rows.map Grid.ofRows
private theorem box27929_12_gram12_run0_eq : (box27929_12_gram10_right.bind (run row27929Orientation.signs 23 0x7031731071a5a785a17585a4a174a75475b3a793547154a8b387a796a59675b39783957376328571537132707130)) = box27929_12_gram12_run0 := by decide +kernel

private theorem box27929_12_gram12_run : box27929_12_gram10_right.bind (run row27929Orientation.signs 23 0x7031731071a5a785a17585a4a174a75475b3a793547154a8b387a796a59675b39783957376328571537132707130) = box27929_12_gram12_run0 :=
  box27929_12_gram12_run0_eq

def box27929_12_gram12 : Tree 12 := .close 23 0x7031731071a5a785a17585a4a174a75475b3a793547154a8b387a796a59675b39783957376328571537132707130
private theorem box27929_12_gram12_checked : box27929_12_gram12.checkToFrom row27929Orientation.signs (fun _ => false) box27929_12_gram10_right = true :=
  Tree.checkToFrom_close_eq box27929_12_gram12_run (by decide +kernel)

def box27929_12_gram10 : Tree 12 := .split 0 0x0 3 7 (42763526122912) box27929_12_gram11 box27929_12_gram12
private theorem box27929_12_gram10_checked : box27929_12_gram10.checkToFrom row27929Orientation.signs (fun _ => false) box27929_12_gram8_right = true :=
  Tree.checkToFrom_split_eq box27929_12_gram10_run box27929_12_gram10_left_eq box27929_12_gram10_right_eq box27929_12_gram11_checked box27929_12_gram12_checked

def box27929_12_gram8 : Tree 12 := .split 6 0xa59695109573507375b39073 0 7 (82505217188110) box27929_12_gram9 box27929_12_gram10
private theorem box27929_12_gram8_checked : box27929_12_gram8.checkToFrom row27929Orientation.signs (fun _ => false) box27929_12_gram7_left = true :=
  Tree.checkToFrom_split_eq box27929_12_gram8_run box27929_12_gram8_left_eq box27929_12_gram8_right_eq box27929_12_gram9_checked box27929_12_gram10_checked

private def box27929_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_12_gram7_right.bind (run row27929Orientation.signs 12 0x54a8a596951095735073857175b391739073b38797837130))).map Grid.toRows)
private def box27929_12_gram13_run0 : Option (Grid 12) := box27929_12_gram13_run0Rows.map Grid.ofRows
private theorem box27929_12_gram13_run0_eq : (box27929_12_gram7_right.bind (run row27929Orientation.signs 12 0x54a8a596951095735073857175b391739073b38797837130)) = box27929_12_gram13_run0 := by decide +kernel

private theorem box27929_12_gram13_run : box27929_12_gram7_right.bind (run row27929Orientation.signs 12 0x54a8a596951095735073857175b391739073b38797837130) = box27929_12_gram13_run0 :=
  box27929_12_gram13_run0_eq

private def box27929_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_12_gram13_run0 0 0 0 7 (82505217188110) false).map Grid.toRows)
private def box27929_12_gram13_left : Option (Grid 12) := box27929_12_gram13_leftRows.map Grid.ofRows
private theorem box27929_12_gram13_left_eq : splitChild? row27929Orientation.signs box27929_12_gram13_run0 0 0 0 7 (82505217188110) false = box27929_12_gram13_left := by decide +kernel

private def box27929_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_12_gram13_run0 0 0 0 7 (82505217188110) true).map Grid.toRows)
private def box27929_12_gram13_right : Option (Grid 12) := box27929_12_gram13_rightRows.map Grid.ofRows
private theorem box27929_12_gram13_right_eq : splitChild? row27929Orientation.signs box27929_12_gram13_run0 0 0 0 7 (82505217188110) true = box27929_12_gram13_right := by decide +kernel

private def box27929_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_12_gram13_left.bind (run row27929Orientation.signs 15 0xa48784a5a785a875847585a4a584a75475b3857385715471537175317130))).map Grid.toRows)
private def box27929_12_gram14_run0 : Option (Grid 12) := box27929_12_gram14_run0Rows.map Grid.ofRows
private theorem box27929_12_gram14_run0_eq : (box27929_12_gram13_left.bind (run row27929Orientation.signs 15 0xa48784a5a785a875847585a4a584a75475b3857385715471537175317130)) = box27929_12_gram14_run0 := by decide +kernel

private theorem box27929_12_gram14_run : box27929_12_gram13_left.bind (run row27929Orientation.signs 15 0xa48784a5a785a875847585a4a584a75475b3857385715471537175317130) = box27929_12_gram14_run0 :=
  box27929_12_gram14_run0_eq

def box27929_12_gram14 : Tree 12 := .close 15 0xa48784a5a785a875847585a4a584a75475b3857385715471537175317130
private theorem box27929_12_gram14_checked : box27929_12_gram14.checkToFrom row27929Orientation.signs (fun _ => false) box27929_12_gram13_left = true :=
  Tree.checkToFrom_close_eq box27929_12_gram14_run (by decide +kernel)

private def box27929_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_12_gram13_right.bind (run row27929Orientation.signs 8 0x71a5a174a754a78585a4857154717130))).map Grid.toRows)
private def box27929_12_gram15_run0 : Option (Grid 12) := box27929_12_gram15_run0Rows.map Grid.ofRows
private theorem box27929_12_gram15_run0_eq : (box27929_12_gram13_right.bind (run row27929Orientation.signs 8 0x71a5a174a754a78585a4857154717130)) = box27929_12_gram15_run0 := by decide +kernel

private theorem box27929_12_gram15_run : box27929_12_gram13_right.bind (run row27929Orientation.signs 8 0x71a5a174a754a78585a4857154717130) = box27929_12_gram15_run0 :=
  box27929_12_gram15_run0_eq

def box27929_12_gram15 : Tree 12 := .close 8 0x71a5a174a754a78585a4857154717130
private theorem box27929_12_gram15_checked : box27929_12_gram15.checkToFrom row27929Orientation.signs (fun _ => false) box27929_12_gram13_right = true :=
  Tree.checkToFrom_close_eq box27929_12_gram15_run (by decide +kernel)

def box27929_12_gram13 : Tree 12 := .split 12 0x54a8a596951095735073857175b391739073b38797837130 0 7 (82505217188110) box27929_12_gram14 box27929_12_gram15
private theorem box27929_12_gram13_checked : box27929_12_gram13.checkToFrom row27929Orientation.signs (fun _ => false) box27929_12_gram7_right = true :=
  Tree.checkToFrom_split_eq box27929_12_gram13_run box27929_12_gram13_left_eq box27929_12_gram13_right_eq box27929_12_gram14_checked box27929_12_gram15_checked

def box27929_12_gram7 : Tree 12 := .split 0 0x0 3 7 (53843290103756) box27929_12_gram8 box27929_12_gram13
private theorem box27929_12_gram7_checked : box27929_12_gram7.checkToFrom row27929Orientation.signs (fun _ => false) box27929_12_gram3_right = true :=
  Tree.checkToFrom_split_eq box27929_12_gram7_run box27929_12_gram7_left_eq box27929_12_gram7_right_eq box27929_12_gram8_checked box27929_12_gram13_checked

def box27929_12_gram3 : Tree 12 := .split 0 0x0 0 7 (67388604715689) box27929_12_gram4 box27929_12_gram7
private theorem box27929_12_gram3_checked : box27929_12_gram3.checkToFrom row27929Orientation.signs (fun _ => false) box27929_12_gram2_left = true :=
  Tree.checkToFrom_split_eq box27929_12_gram3_run box27929_12_gram3_left_eq box27929_12_gram3_right_eq box27929_12_gram4_checked box27929_12_gram7_checked

private def box27929_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_12_gram2_right.bind (run row27929Orientation.signs 13 0x321052b321303210213032102130321021303210b38776533270))).map Grid.toRows)
private def box27929_12_gram16_run0 : Option (Grid 12) := box27929_12_gram16_run0Rows.map Grid.ofRows
private theorem box27929_12_gram16_run0_eq : (box27929_12_gram2_right.bind (run row27929Orientation.signs 13 0x321052b321303210213032102130321021303210b38776533270)) = box27929_12_gram16_run0 := by decide +kernel

private theorem box27929_12_gram16_run : box27929_12_gram2_right.bind (run row27929Orientation.signs 13 0x321052b321303210213032102130321021303210b38776533270) = box27929_12_gram16_run0 :=
  box27929_12_gram16_run0_eq

private def box27929_12_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_12_gram16_run0 0 0 0 7 (67388604715689) false).map Grid.toRows)
private def box27929_12_gram16_left : Option (Grid 12) := box27929_12_gram16_leftRows.map Grid.ofRows
private theorem box27929_12_gram16_left_eq : splitChild? row27929Orientation.signs box27929_12_gram16_run0 0 0 0 7 (67388604715689) false = box27929_12_gram16_left := by decide +kernel

private def box27929_12_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_12_gram16_run0 0 0 0 7 (67388604715689) true).map Grid.toRows)
private def box27929_12_gram16_right : Option (Grid 12) := box27929_12_gram16_rightRows.map Grid.ofRows
private theorem box27929_12_gram16_right_eq : splitChild? row27929Orientation.signs box27929_12_gram16_run0 0 0 0 7 (67388604715689) true = box27929_12_gram16_right := by decide +kernel

private def box27929_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_12_gram16_left.bind (run row27929Orientation.signs 9 0xb38773b5b37575b375315321327071307320))).map Grid.toRows)
private def box27929_12_gram17_run0 : Option (Grid 12) := box27929_12_gram17_run0Rows.map Grid.ofRows
private theorem box27929_12_gram17_run0_eq : (box27929_12_gram16_left.bind (run row27929Orientation.signs 9 0xb38773b5b37575b375315321327071307320)) = box27929_12_gram17_run0 := by decide +kernel

private theorem box27929_12_gram17_run : box27929_12_gram16_left.bind (run row27929Orientation.signs 9 0xb38773b5b37575b375315321327071307320) = box27929_12_gram17_run0 :=
  box27929_12_gram17_run0_eq

def box27929_12_gram17 : Tree 12 := .close 9 0xb38773b5b37575b375315321327071307320
private theorem box27929_12_gram17_checked : box27929_12_gram17.checkToFrom row27929Orientation.signs (fun _ => false) box27929_12_gram16_left = true :=
  Tree.checkToFrom_close_eq box27929_12_gram17_run (by decide +kernel)

private def box27929_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_12_gram16_right.bind (run row27929Orientation.signs 8 0x32102130321052b32130321021303270))).map Grid.toRows)
private def box27929_12_gram18_run0 : Option (Grid 12) := box27929_12_gram18_run0Rows.map Grid.ofRows
private theorem box27929_12_gram18_run0_eq : (box27929_12_gram16_right.bind (run row27929Orientation.signs 8 0x32102130321052b32130321021303270)) = box27929_12_gram18_run0 := by decide +kernel

private theorem box27929_12_gram18_run : box27929_12_gram16_right.bind (run row27929Orientation.signs 8 0x32102130321052b32130321021303270) = box27929_12_gram18_run0 :=
  box27929_12_gram18_run0_eq

private def box27929_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_12_gram18_run0 0 0 3 7 (98162346027132) false).map Grid.toRows)
private def box27929_12_gram18_left : Option (Grid 12) := box27929_12_gram18_leftRows.map Grid.ofRows
private theorem box27929_12_gram18_left_eq : splitChild? row27929Orientation.signs box27929_12_gram18_run0 0 0 3 7 (98162346027132) false = box27929_12_gram18_left := by decide +kernel

private def box27929_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27929Orientation.signs box27929_12_gram18_run0 0 0 3 7 (98162346027132) true).map Grid.toRows)
private def box27929_12_gram18_right : Option (Grid 12) := box27929_12_gram18_rightRows.map Grid.ofRows
private theorem box27929_12_gram18_right_eq : splitChild? row27929Orientation.signs box27929_12_gram18_run0 0 0 3 7 (98162346027132) true = box27929_12_gram18_right := by decide +kernel

private def box27929_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_12_gram18_left.bind (run row27929Orientation.signs 32 0xa074a0544091a57154715071a75194a091a091809470751080b771a5b0a5a175a075ba74a174a754b463a0814031a790a74064a994a6a175a075a174a0814351a790a74064a954a8a596a175a075a17475b3819395738573b653a08154714031532194a0a790947085b7a5969175a075a17475b352b3a081435140315321a7909510a596a175a07552b381939573b2735073a062a08154714351b0515321a79021309510321060a9a5969175a18475b352b38193957360735073a062b132a281a08154717621532121309510321091756175a18475b352b38193957360735073a062762153219175617552b39573b273a28175b39073762153219180213043b73297b38752b39783b27382736173807360737130))).map Grid.toRows)
private def box27929_12_gram19_run0 : Option (Grid 12) := box27929_12_gram19_run0Rows.map Grid.ofRows
private theorem box27929_12_gram19_run0_eq : (box27929_12_gram18_left.bind (run row27929Orientation.signs 32 0xa074a0544091a57154715071a75194a091a091809470751080b771a5b0a5a175a075ba74a174a754b463a0814031a790a74064a994a6a175a075a174a0814351a790a74064a954a8a596a175a075a17475b3819395738573b653a08154714031532194a0a790947085b7a5969175a075a17475b352b3a081435140315321a7909510a596a175a07552b381939573b2735073a062a08154714351b0515321a79021309510321060a9a5969175a18475b352b38193957360735073a062b132a281a08154717621532121309510321091756175a18475b352b38193957360735073a062762153219175617552b39573b273a28175b39073762153219180213043b73297b38752b39783b27382736173807360737130)) = box27929_12_gram19_run0 := by decide +kernel

private def box27929_12_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_12_gram19_run0.bind (run row27929Orientation.signs 32 0xa074a0544091a57154715071a75194a091a091809470751080b771a5b0a5a175a075ba74a174a754b463a0814031a790a74064a994a6a175a075a174a0814351a790a74064a954a8a596a175a075a17475b3819395738573b653a08154714031532194a0a790947085b7a5969175a075a17475b352b3a081435140315321a7909510a596a175a07552b381939573b2735073a062a08154714351b0515321a79021309510321060a9a5969175a18475b352b38193957360735073a062b132a281a08154717621532121309510321091756175a184))).map Grid.toRows)
private def box27929_12_gram19_run32 : Option (Grid 12) := box27929_12_gram19_run32Rows.map Grid.ofRows
private theorem box27929_12_gram19_run32_eq : (box27929_12_gram19_run0.bind (run row27929Orientation.signs 32 0xa074a0544091a57154715071a75194a091a091809470751080b771a5b0a5a175a075ba74a174a754b463a0814031a790a74064a994a6a175a075a174a0814351a790a74064a954a8a596a175a075a17475b3819395738573b653a08154714031532194a0a790947085b7a5969175a075a17475b352b3a081435140315321a7909510a596a175a07552b381939573b2735073a062a08154714351b0515321a79021309510321060a9a5969175a18475b352b38193957360735073a062b132a281a08154717621532121309510321091756175a184)) = box27929_12_gram19_run32 := by decide +kernel

private def box27929_12_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_12_gram19_run32.bind (run row27929Orientation.signs 32 0xa074a0544091a57154715071a75194a091a091809470751080b771a5b0a5a175a075ba74a174a754b463a0814031a790a74064a994a6a175a075a174a0814351a790a74064a954a8a596a175a075a17475b3819395738573b653a08154714031532194a0a790947085b7a5969175a075a17475b352b3a081435140315321a7909510a596a175a07552b381939573b2735073a062))).map Grid.toRows)
private def box27929_12_gram19_run64 : Option (Grid 12) := box27929_12_gram19_run64Rows.map Grid.ofRows
private theorem box27929_12_gram19_run64_eq : (box27929_12_gram19_run32.bind (run row27929Orientation.signs 32 0xa074a0544091a57154715071a75194a091a091809470751080b771a5b0a5a175a075ba74a174a754b463a0814031a790a74064a994a6a175a075a174a0814351a790a74064a954a8a596a175a075a17475b3819395738573b653a08154714031532194a0a790947085b7a5969175a075a17475b352b3a081435140315321a7909510a596a175a07552b381939573b2735073a062)) = box27929_12_gram19_run64 := by decide +kernel

private def box27929_12_gram19_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_12_gram19_run64.bind (run row27929Orientation.signs 32 0xa074a0544091a57154715071a75194a091a091809470751080b771a5b0a5a175a075ba74a174a754b463a0814031a790a74064a994a6a175a075a174a0814351a790a74064a954a8a596a175a075a17475b38193))).map Grid.toRows)
private def box27929_12_gram19_run96 : Option (Grid 12) := box27929_12_gram19_run96Rows.map Grid.ofRows
private theorem box27929_12_gram19_run96_eq : (box27929_12_gram19_run64.bind (run row27929Orientation.signs 32 0xa074a0544091a57154715071a75194a091a091809470751080b771a5b0a5a175a075ba74a174a754b463a0814031a790a74064a994a6a175a075a174a0814351a790a74064a954a8a596a175a075a17475b38193)) = box27929_12_gram19_run96 := by decide +kernel

private def box27929_12_gram19_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_12_gram19_run96.bind (run row27929Orientation.signs 10 0xa074a0544091a57154715071a75194a091a09180))).map Grid.toRows)
private def box27929_12_gram19_run128 : Option (Grid 12) := box27929_12_gram19_run128Rows.map Grid.ofRows
private theorem box27929_12_gram19_run128_eq : (box27929_12_gram19_run96.bind (run row27929Orientation.signs 10 0xa074a0544091a57154715071a75194a091a09180)) = box27929_12_gram19_run128 := by decide +kernel

private theorem box27929_12_gram19_run : box27929_12_gram18_left.bind (run row27929Orientation.signs 138 0xa074a0544091a57154715071a75194a091a091809470751080b771a5b0a5a175a075ba74a174a754b463a0814031a790a74064a994a6a175a075a174a0814351a790a74064a954a8a596a175a075a17475b3819395738573b653a08154714031532194a0a790947085b7a5969175a075a17475b352b3a081435140315321a7909510a596a175a07552b381939573b2735073a062a08154714351b0515321a79021309510321060a9a5969175a18475b352b38193957360735073a062b132a281a08154717621532121309510321091756175a18475b352b38193957360735073a062762153219175617552b39573b273a28175b39073762153219180213043b73297b38752b39783b27382736173807360737130) = box27929_12_gram19_run128 :=
  run_from_eq row27929Orientation.signs 32 106 0xa074a0544091a57154715071a75194a091a091809470751080b771a5b0a5a175a075ba74a174a754b463a0814031a790a74064a994a6a175a075a174a0814351a790a74064a954a8a596a175a075a17475b3819395738573b653a08154714031532194a0a790947085b7a5969175a075a17475b352b3a081435140315321a7909510a596a175a07552b381939573b2735073a062a08154714351b0515321a79021309510321060a9a5969175a18475b352b38193957360735073a062b132a281a08154717621532121309510321091756175a18475b352b38193957360735073a062762153219175617552b39573b273a28175b39073762153219180213043b73297b38752b39783b27382736173807360737130 box27929_12_gram19_run0_eq (run_from_eq row27929Orientation.signs 32 74 0xa074a0544091a57154715071a75194a091a091809470751080b771a5b0a5a175a075ba74a174a754b463a0814031a790a74064a994a6a175a075a174a0814351a790a74064a954a8a596a175a075a17475b3819395738573b653a08154714031532194a0a790947085b7a5969175a075a17475b352b3a081435140315321a7909510a596a175a07552b381939573b2735073a062a08154714351b0515321a79021309510321060a9a5969175a18475b352b38193957360735073a062b132a281a08154717621532121309510321091756175a184 box27929_12_gram19_run32_eq (run_from_eq row27929Orientation.signs 32 42 0xa074a0544091a57154715071a75194a091a091809470751080b771a5b0a5a175a075ba74a174a754b463a0814031a790a74064a994a6a175a075a174a0814351a790a74064a954a8a596a175a075a17475b3819395738573b653a08154714031532194a0a790947085b7a5969175a075a17475b352b3a081435140315321a7909510a596a175a07552b381939573b2735073a062 box27929_12_gram19_run64_eq (run_from_eq row27929Orientation.signs 32 10 0xa074a0544091a57154715071a75194a091a091809470751080b771a5b0a5a175a075ba74a174a754b463a0814031a790a74064a994a6a175a075a174a0814351a790a74064a954a8a596a175a075a17475b38193 box27929_12_gram19_run96_eq (box27929_12_gram19_run128_eq))))

def box27929_12_gram19 : Tree 12 := .close 138 0xa074a0544091a57154715071a75194a091a091809470751080b771a5b0a5a175a075ba74a174a754b463a0814031a790a74064a994a6a175a075a174a0814351a790a74064a954a8a596a175a075a17475b3819395738573b653a08154714031532194a0a790947085b7a5969175a075a17475b352b3a081435140315321a7909510a596a175a07552b381939573b2735073a062a08154714351b0515321a79021309510321060a9a5969175a18475b352b38193957360735073a062b132a281a08154717621532121309510321091756175a18475b352b38193957360735073a062762153219175617552b39573b273a28175b39073762153219180213043b73297b38752b39783b27382736173807360737130
private theorem box27929_12_gram19_checked : box27929_12_gram19.checkToFrom row27929Orientation.signs (fun _ => false) box27929_12_gram18_left = true :=
  Tree.checkToFrom_close_eq box27929_12_gram19_run (by decide +kernel)

private def box27929_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_12_gram18_right.bind (run row27929Orientation.signs 32 0xb0877096b0a5a0756075ba7475b39783907380735073a081b451705154317621532153707350b150a740753021303210a796a59695766175a18475b352b38193b2735073b1537153a162a0629132a281a0814081b051762153219570213032106097509795766175a18475b352b38193b2739273827360739162b13276215321a0219180213043b73297b387b287b08752b397839283b2738273907380736132a2818271532132707130))).map Grid.toRows)
private def box27929_12_gram20_run0 : Option (Grid 12) := box27929_12_gram20_run0Rows.map Grid.ofRows
private theorem box27929_12_gram20_run0_eq : (box27929_12_gram18_right.bind (run row27929Orientation.signs 32 0xb0877096b0a5a0756075ba7475b39783907380735073a081b451705154317621532153707350b150a740753021303210a796a59695766175a18475b352b38193b2735073b1537153a162a0629132a281a0814081b051762153219570213032106097509795766175a18475b352b38193b2739273827360739162b13276215321a0219180213043b73297b387b287b08752b397839283b2738273907380736132a2818271532132707130)) = box27929_12_gram20_run0 := by decide +kernel

private def box27929_12_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_12_gram20_run0.bind (run row27929Orientation.signs 32 0xb0877096b0a5a0756075ba7475b39783907380735073a081b451705154317621532153707350b150a740753021303210a796a59695766175a18475b352b38193b2735073b1537153a162a0629132a281a0814081b051762153219570213032106097509795766175a184))).map Grid.toRows)
private def box27929_12_gram20_run32 : Option (Grid 12) := box27929_12_gram20_run32Rows.map Grid.ofRows
private theorem box27929_12_gram20_run32_eq : (box27929_12_gram20_run0.bind (run row27929Orientation.signs 32 0xb0877096b0a5a0756075ba7475b39783907380735073a081b451705154317621532153707350b150a740753021303210a796a59695766175a18475b352b38193b2735073b1537153a162a0629132a281a0814081b051762153219570213032106097509795766175a184)) = box27929_12_gram20_run32 := by decide +kernel

private def box27929_12_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27929_12_gram20_run32.bind (run row27929Orientation.signs 21 0xb0877096b0a5a0756075ba7475b39783907380735073a081b451705154317621532153707350b150a740))).map Grid.toRows)
private def box27929_12_gram20_run64 : Option (Grid 12) := box27929_12_gram20_run64Rows.map Grid.ofRows
private theorem box27929_12_gram20_run64_eq : (box27929_12_gram20_run32.bind (run row27929Orientation.signs 21 0xb0877096b0a5a0756075ba7475b39783907380735073a081b451705154317621532153707350b150a740)) = box27929_12_gram20_run64 := by decide +kernel

private theorem box27929_12_gram20_run : box27929_12_gram18_right.bind (run row27929Orientation.signs 85 0xb0877096b0a5a0756075ba7475b39783907380735073a081b451705154317621532153707350b150a740753021303210a796a59695766175a18475b352b38193b2735073b1537153a162a0629132a281a0814081b051762153219570213032106097509795766175a18475b352b38193b2739273827360739162b13276215321a0219180213043b73297b387b287b08752b397839283b2738273907380736132a2818271532132707130) = box27929_12_gram20_run64 :=
  run_from_eq row27929Orientation.signs 32 53 0xb0877096b0a5a0756075ba7475b39783907380735073a081b451705154317621532153707350b150a740753021303210a796a59695766175a18475b352b38193b2735073b1537153a162a0629132a281a0814081b051762153219570213032106097509795766175a18475b352b38193b2739273827360739162b13276215321a0219180213043b73297b387b287b08752b397839283b2738273907380736132a2818271532132707130 box27929_12_gram20_run0_eq (run_from_eq row27929Orientation.signs 32 21 0xb0877096b0a5a0756075ba7475b39783907380735073a081b451705154317621532153707350b150a740753021303210a796a59695766175a18475b352b38193b2735073b1537153a162a0629132a281a0814081b051762153219570213032106097509795766175a184 box27929_12_gram20_run32_eq (box27929_12_gram20_run64_eq))

def box27929_12_gram20 : Tree 12 := .close 85 0xb0877096b0a5a0756075ba7475b39783907380735073a081b451705154317621532153707350b150a740753021303210a796a59695766175a18475b352b38193b2735073b1537153a162a0629132a281a0814081b051762153219570213032106097509795766175a18475b352b38193b2739273827360739162b13276215321a0219180213043b73297b387b287b08752b397839283b2738273907380736132a2818271532132707130
private theorem box27929_12_gram20_checked : box27929_12_gram20.checkToFrom row27929Orientation.signs (fun _ => false) box27929_12_gram18_right = true :=
  Tree.checkToFrom_close_eq box27929_12_gram20_run (by decide +kernel)

def box27929_12_gram18 : Tree 12 := .split 8 0x32102130321052b32130321021303270 3 7 (98162346027132) box27929_12_gram19 box27929_12_gram20
private theorem box27929_12_gram18_checked : box27929_12_gram18.checkToFrom row27929Orientation.signs (fun _ => false) box27929_12_gram16_right = true :=
  Tree.checkToFrom_split_eq box27929_12_gram18_run box27929_12_gram18_left_eq box27929_12_gram18_right_eq box27929_12_gram19_checked box27929_12_gram20_checked

def box27929_12_gram16 : Tree 12 := .split 13 0x321052b321303210213032102130321021303210b38776533270 0 7 (67388604715689) box27929_12_gram17 box27929_12_gram18
private theorem box27929_12_gram16_checked : box27929_12_gram16.checkToFrom row27929Orientation.signs (fun _ => false) box27929_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box27929_12_gram16_run box27929_12_gram16_left_eq box27929_12_gram16_right_eq box27929_12_gram17_checked box27929_12_gram18_checked

def box27929_12_gram2 : Tree 12 := .split 0 0x0 3 7 (76002818065444) box27929_12_gram3 box27929_12_gram16
theorem box27929_12_gram2_checked : box27929_12_gram2.checkToFrom row27929Orientation.signs (fun _ => false) box27929_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box27929_12_gram2_run box27929_12_gram2_left_eq box27929_12_gram2_right_eq box27929_12_gram3_checked box27929_12_gram16_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
