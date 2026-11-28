module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.Bounds

/-! # Gram checks for row 12112 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_25_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram1_left.bind (run row12112Orientation.signs 2 0x32606032))).map Grid.toRows)
private def box12112_25_gram2_run0 : Option (Grid 12) := box12112_25_gram2_run0Rows.map Grid.ofRows
private theorem box12112_25_gram2_run0_eq : (box12112_25_gram1_left.bind (run row12112Orientation.signs 2 0x32606032)) = box12112_25_gram2_run0 := by decide +kernel

private theorem box12112_25_gram2_run : box12112_25_gram1_left.bind (run row12112Orientation.signs 2 0x32606032) = box12112_25_gram2_run0 :=
  box12112_25_gram2_run0_eq

private def box12112_25_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram2_run0 0 0 2 8 (-112778042260471) false).map Grid.toRows)
private def box12112_25_gram2_left : Option (Grid 12) := box12112_25_gram2_leftRows.map Grid.ofRows
private theorem box12112_25_gram2_left_eq : splitChild? row12112Orientation.signs box12112_25_gram2_run0 0 0 2 8 (-112778042260471) false = box12112_25_gram2_left := by decide +kernel

private def box12112_25_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram2_run0 0 0 2 8 (-112778042260471) true).map Grid.toRows)
private def box12112_25_gram2_right : Option (Grid 12) := box12112_25_gram2_rightRows.map Grid.ofRows
private theorem box12112_25_gram2_right_eq : splitChild? row12112Orientation.signs box12112_25_gram2_run0 0 0 2 8 (-112778042260471) true = box12112_25_gram2_right := by decide +kernel

private def box12112_25_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram2_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_25_gram3_run0 : Option (Grid 12) := box12112_25_gram3_run0Rows.map Grid.ofRows
private theorem box12112_25_gram3_run0_eq : (box12112_25_gram2_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_25_gram3_run0 := by decide +kernel

private theorem box12112_25_gram3_run : box12112_25_gram2_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_25_gram3_run0 :=
  box12112_25_gram3_run0_eq

private def box12112_25_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram3_run0 0 0 3 6 (-121995195479076) false).map Grid.toRows)
private def box12112_25_gram3_left : Option (Grid 12) := box12112_25_gram3_leftRows.map Grid.ofRows
private theorem box12112_25_gram3_left_eq : splitChild? row12112Orientation.signs box12112_25_gram3_run0 0 0 3 6 (-121995195479076) false = box12112_25_gram3_left := by decide +kernel

private def box12112_25_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram3_run0 0 0 3 6 (-121995195479076) true).map Grid.toRows)
private def box12112_25_gram3_right : Option (Grid 12) := box12112_25_gram3_rightRows.map Grid.ofRows
private theorem box12112_25_gram3_right_eq : splitChild? row12112Orientation.signs box12112_25_gram3_run0 0 0 3 6 (-121995195479076) true = box12112_25_gram3_right := by decide +kernel

private def box12112_25_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram3_left.bind (run row12112Orientation.signs 9 0x976272989287928676838673827372638632))).map Grid.toRows)
private def box12112_25_gram4_run0 : Option (Grid 12) := box12112_25_gram4_run0Rows.map Grid.ofRows
private theorem box12112_25_gram4_run0_eq : (box12112_25_gram3_left.bind (run row12112Orientation.signs 9 0x976272989287928676838673827372638632)) = box12112_25_gram4_run0 := by decide +kernel

private theorem box12112_25_gram4_run : box12112_25_gram3_left.bind (run row12112Orientation.signs 9 0x976272989287928676838673827372638632) = box12112_25_gram4_run0 :=
  box12112_25_gram4_run0_eq

def box12112_25_gram4 : Tree 12 := .close 9 0x976272989287928676838673827372638632
private theorem box12112_25_gram4_checked : box12112_25_gram4.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram3_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram4_run (by decide +kernel)

private def box12112_25_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram3_right.bind (run row12112Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12112_25_gram5_run0 : Option (Grid 12) := box12112_25_gram5_run0Rows.map Grid.ofRows
private theorem box12112_25_gram5_run0_eq : (box12112_25_gram3_right.bind (run row12112Orientation.signs 1 0x7263)) = box12112_25_gram5_run0 := by decide +kernel

private theorem box12112_25_gram5_run : box12112_25_gram3_right.bind (run row12112Orientation.signs 1 0x7263) = box12112_25_gram5_run0 :=
  box12112_25_gram5_run0_eq

private def box12112_25_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram5_run0 0 0 2 3 (69513313668360) false).map Grid.toRows)
private def box12112_25_gram5_left : Option (Grid 12) := box12112_25_gram5_leftRows.map Grid.ofRows
private theorem box12112_25_gram5_left_eq : splitChild? row12112Orientation.signs box12112_25_gram5_run0 0 0 2 3 (69513313668360) false = box12112_25_gram5_left := by decide +kernel

private def box12112_25_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram5_run0 0 0 2 3 (69513313668360) true).map Grid.toRows)
private def box12112_25_gram5_right : Option (Grid 12) := box12112_25_gram5_rightRows.map Grid.ofRows
private theorem box12112_25_gram5_right_eq : splitChild? row12112Orientation.signs box12112_25_gram5_run0 0 0 2 3 (69513313668360) true = box12112_25_gram5_right := by decide +kernel

private def box12112_25_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram5_left.bind (run row12112Orientation.signs 3 0x728360322130))).map Grid.toRows)
private def box12112_25_gram6_run0 : Option (Grid 12) := box12112_25_gram6_run0Rows.map Grid.ofRows
private theorem box12112_25_gram6_run0_eq : (box12112_25_gram5_left.bind (run row12112Orientation.signs 3 0x728360322130)) = box12112_25_gram6_run0 := by decide +kernel

private theorem box12112_25_gram6_run : box12112_25_gram5_left.bind (run row12112Orientation.signs 3 0x728360322130) = box12112_25_gram6_run0 :=
  box12112_25_gram6_run0_eq

private def box12112_25_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram6_run0 0 0 2 8 (-146674979048728) false).map Grid.toRows)
private def box12112_25_gram6_left : Option (Grid 12) := box12112_25_gram6_leftRows.map Grid.ofRows
private theorem box12112_25_gram6_left_eq : splitChild? row12112Orientation.signs box12112_25_gram6_run0 0 0 2 8 (-146674979048728) false = box12112_25_gram6_left := by decide +kernel

private def box12112_25_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram6_run0 0 0 2 8 (-146674979048728) true).map Grid.toRows)
private def box12112_25_gram6_right : Option (Grid 12) := box12112_25_gram6_rightRows.map Grid.ofRows
private theorem box12112_25_gram6_right_eq : splitChild? row12112Orientation.signs box12112_25_gram6_run0 0 0 2 8 (-146674979048728) true = box12112_25_gram6_right := by decide +kernel

private def box12112_25_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram6_left.bind (run row12112Orientation.signs 19 0x6321613021303210639861972197927686739372637291726172763272989276768372838632))).map Grid.toRows)
private def box12112_25_gram7_run0 : Option (Grid 12) := box12112_25_gram7_run0Rows.map Grid.ofRows
private theorem box12112_25_gram7_run0_eq : (box12112_25_gram6_left.bind (run row12112Orientation.signs 19 0x6321613021303210639861972197927686739372637291726172763272989276768372838632)) = box12112_25_gram7_run0 := by decide +kernel

private theorem box12112_25_gram7_run : box12112_25_gram6_left.bind (run row12112Orientation.signs 19 0x6321613021303210639861972197927686739372637291726172763272989276768372838632) = box12112_25_gram7_run0 :=
  box12112_25_gram7_run0_eq

def box12112_25_gram7 : Tree 12 := .close 19 0x6321613021303210639861972197927686739372637291726172763272989276768372838632
private theorem box12112_25_gram7_checked : box12112_25_gram7.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram6_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram7_run (by decide +kernel)

private theorem box12112_25_gram8_run : box12112_25_gram6_right.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram6_right :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram6_right

private def box12112_25_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram6_right 0 0 3 6 (-98381927949954) false).map Grid.toRows)
private def box12112_25_gram8_left : Option (Grid 12) := box12112_25_gram8_leftRows.map Grid.ofRows
private theorem box12112_25_gram8_left_eq : splitChild? row12112Orientation.signs box12112_25_gram6_right 0 0 3 6 (-98381927949954) false = box12112_25_gram8_left := by decide +kernel

private def box12112_25_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram6_right 0 0 3 6 (-98381927949954) true).map Grid.toRows)
private def box12112_25_gram8_right : Option (Grid 12) := box12112_25_gram8_rightRows.map Grid.ofRows
private theorem box12112_25_gram8_right_eq : splitChild? row12112Orientation.signs box12112_25_gram6_right 0 0 3 6 (-98381927949954) true = box12112_25_gram8_right := by decide +kernel

private def box12112_25_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram8_left.bind (run row12112Orientation.signs 9 0x639893659582658293729286867386326532))).map Grid.toRows)
private def box12112_25_gram9_run0 : Option (Grid 12) := box12112_25_gram9_run0Rows.map Grid.ofRows
private theorem box12112_25_gram9_run0_eq : (box12112_25_gram8_left.bind (run row12112Orientation.signs 9 0x639893659582658293729286867386326532)) = box12112_25_gram9_run0 := by decide +kernel

private theorem box12112_25_gram9_run : box12112_25_gram8_left.bind (run row12112Orientation.signs 9 0x639893659582658293729286867386326532) = box12112_25_gram9_run0 :=
  box12112_25_gram9_run0_eq

def box12112_25_gram9 : Tree 12 := .close 9 0x639893659582658293729286867386326532
private theorem box12112_25_gram9_checked : box12112_25_gram9.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram8_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram9_run (by decide +kernel)

private def box12112_25_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram8_right.bind (run row12112Orientation.signs 2 0x86737263))).map Grid.toRows)
private def box12112_25_gram10_run0 : Option (Grid 12) := box12112_25_gram10_run0Rows.map Grid.ofRows
private theorem box12112_25_gram10_run0_eq : (box12112_25_gram8_right.bind (run row12112Orientation.signs 2 0x86737263)) = box12112_25_gram10_run0 := by decide +kernel

private theorem box12112_25_gram10_run : box12112_25_gram8_right.bind (run row12112Orientation.signs 2 0x86737263) = box12112_25_gram10_run0 :=
  box12112_25_gram10_run0_eq

private def box12112_25_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram10_run0 0 0 2 3 (48324149009719) false).map Grid.toRows)
private def box12112_25_gram10_left : Option (Grid 12) := box12112_25_gram10_leftRows.map Grid.ofRows
private theorem box12112_25_gram10_left_eq : splitChild? row12112Orientation.signs box12112_25_gram10_run0 0 0 2 3 (48324149009719) false = box12112_25_gram10_left := by decide +kernel

private def box12112_25_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram10_run0 0 0 2 3 (48324149009719) true).map Grid.toRows)
private def box12112_25_gram10_right : Option (Grid 12) := box12112_25_gram10_rightRows.map Grid.ofRows
private theorem box12112_25_gram10_right_eq : splitChild? row12112Orientation.signs box12112_25_gram10_run0 0 0 2 3 (48324149009719) true = box12112_25_gram10_right := by decide +kernel

private def box12112_25_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram10_left.bind (run row12112Orientation.signs 4 0x9271728365322130))).map Grid.toRows)
private def box12112_25_gram11_run0 : Option (Grid 12) := box12112_25_gram11_run0Rows.map Grid.ofRows
private theorem box12112_25_gram11_run0_eq : (box12112_25_gram10_left.bind (run row12112Orientation.signs 4 0x9271728365322130)) = box12112_25_gram11_run0 := by decide +kernel

private theorem box12112_25_gram11_run : box12112_25_gram10_left.bind (run row12112Orientation.signs 4 0x9271728365322130) = box12112_25_gram11_run0 :=
  box12112_25_gram11_run0_eq

private def box12112_25_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram11_run0 0 0 2 8 (-129726510654600) false).map Grid.toRows)
private def box12112_25_gram11_left : Option (Grid 12) := box12112_25_gram11_leftRows.map Grid.ofRows
private theorem box12112_25_gram11_left_eq : splitChild? row12112Orientation.signs box12112_25_gram11_run0 0 0 2 8 (-129726510654600) false = box12112_25_gram11_left := by decide +kernel

private def box12112_25_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram11_run0 0 0 2 8 (-129726510654600) true).map Grid.toRows)
private def box12112_25_gram11_right : Option (Grid 12) := box12112_25_gram11_rightRows.map Grid.ofRows
private theorem box12112_25_gram11_right_eq : splitChild? row12112Orientation.signs box12112_25_gram11_run0 0 0 2 8 (-129726510654600) true = box12112_25_gram11_right := by decide +kernel

private def box12112_25_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram11_left.bind (run row12112Orientation.signs 25 0x9721213072983296639592859365659395639582917265329271639872989276936595829172927192867683728365828632))).map Grid.toRows)
private def box12112_25_gram12_run0 : Option (Grid 12) := box12112_25_gram12_run0Rows.map Grid.ofRows
private theorem box12112_25_gram12_run0_eq : (box12112_25_gram11_left.bind (run row12112Orientation.signs 25 0x9721213072983296639592859365659395639582917265329271639872989276936595829172927192867683728365828632)) = box12112_25_gram12_run0 := by decide +kernel

private theorem box12112_25_gram12_run : box12112_25_gram11_left.bind (run row12112Orientation.signs 25 0x9721213072983296639592859365659395639582917265329271639872989276936595829172927192867683728365828632) = box12112_25_gram12_run0 :=
  box12112_25_gram12_run0_eq

def box12112_25_gram12 : Tree 12 := .close 25 0x9721213072983296639592859365659395639582917265329271639872989276936595829172927192867683728365828632
private theorem box12112_25_gram12_checked : box12112_25_gram12.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram11_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram12_run (by decide +kernel)

private def box12112_25_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram11_right.bind (run row12112Orientation.signs 4 0x9582936292868632))).map Grid.toRows)
private def box12112_25_gram13_run0 : Option (Grid 12) := box12112_25_gram13_run0Rows.map Grid.ofRows
private theorem box12112_25_gram13_run0_eq : (box12112_25_gram11_right.bind (run row12112Orientation.signs 4 0x9582936292868632)) = box12112_25_gram13_run0 := by decide +kernel

private theorem box12112_25_gram13_run : box12112_25_gram11_right.bind (run row12112Orientation.signs 4 0x9582936292868632) = box12112_25_gram13_run0 :=
  box12112_25_gram13_run0_eq

private def box12112_25_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram13_run0 0 0 3 6 (-86575294185393) false).map Grid.toRows)
private def box12112_25_gram13_left : Option (Grid 12) := box12112_25_gram13_leftRows.map Grid.ofRows
private theorem box12112_25_gram13_left_eq : splitChild? row12112Orientation.signs box12112_25_gram13_run0 0 0 3 6 (-86575294185393) false = box12112_25_gram13_left := by decide +kernel

private def box12112_25_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram13_run0 0 0 3 6 (-86575294185393) true).map Grid.toRows)
private def box12112_25_gram13_right : Option (Grid 12) := box12112_25_gram13_rightRows.map Grid.ofRows
private theorem box12112_25_gram13_right_eq : splitChild? row12112Orientation.signs box12112_25_gram13_run0 0 0 3 6 (-86575294185393) true = box12112_25_gram13_right := by decide +kernel

private def box12112_25_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram13_left.bind (run row12112Orientation.signs 4 0x6398936586326532))).map Grid.toRows)
private def box12112_25_gram14_run0 : Option (Grid 12) := box12112_25_gram14_run0Rows.map Grid.ofRows
private theorem box12112_25_gram14_run0_eq : (box12112_25_gram13_left.bind (run row12112Orientation.signs 4 0x6398936586326532)) = box12112_25_gram14_run0 := by decide +kernel

private theorem box12112_25_gram14_run : box12112_25_gram13_left.bind (run row12112Orientation.signs 4 0x6398936586326532) = box12112_25_gram14_run0 :=
  box12112_25_gram14_run0_eq

def box12112_25_gram14 : Tree 12 := .close 4 0x6398936586326532
private theorem box12112_25_gram14_checked : box12112_25_gram14.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram13_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram14_run (by decide +kernel)

private def box12112_25_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram13_right.bind (run row12112Orientation.signs 6 0x936595826582917292868632))).map Grid.toRows)
private def box12112_25_gram15_run0 : Option (Grid 12) := box12112_25_gram15_run0Rows.map Grid.ofRows
private theorem box12112_25_gram15_run0_eq : (box12112_25_gram13_right.bind (run row12112Orientation.signs 6 0x936595826582917292868632)) = box12112_25_gram15_run0 := by decide +kernel

private theorem box12112_25_gram15_run : box12112_25_gram13_right.bind (run row12112Orientation.signs 6 0x936595826582917292868632) = box12112_25_gram15_run0 :=
  box12112_25_gram15_run0_eq

private def box12112_25_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram15_run0 0 0 2 3 (37729566680398) false).map Grid.toRows)
private def box12112_25_gram15_left : Option (Grid 12) := box12112_25_gram15_leftRows.map Grid.ofRows
private theorem box12112_25_gram15_left_eq : splitChild? row12112Orientation.signs box12112_25_gram15_run0 0 0 2 3 (37729566680398) false = box12112_25_gram15_left := by decide +kernel

private def box12112_25_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram15_run0 0 0 2 3 (37729566680398) true).map Grid.toRows)
private def box12112_25_gram15_right : Option (Grid 12) := box12112_25_gram15_rightRows.map Grid.ofRows
private theorem box12112_25_gram15_right_eq : splitChild? row12112Orientation.signs box12112_25_gram15_run0 0 0 2 3 (37729566680398) true = box12112_25_gram15_right := by decide +kernel

private def box12112_25_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram15_left.bind (run row12112Orientation.signs 6 0x928595639382538265329271))).map Grid.toRows)
private def box12112_25_gram16_run0 : Option (Grid 12) := box12112_25_gram16_run0Rows.map Grid.ofRows
private theorem box12112_25_gram16_run0_eq : (box12112_25_gram15_left.bind (run row12112Orientation.signs 6 0x928595639382538265329271)) = box12112_25_gram16_run0 := by decide +kernel

private theorem box12112_25_gram16_run : box12112_25_gram15_left.bind (run row12112Orientation.signs 6 0x928595639382538265329271) = box12112_25_gram16_run0 :=
  box12112_25_gram16_run0_eq

def box12112_25_gram16 : Tree 12 := .close 6 0x928595639382538265329271
private theorem box12112_25_gram16_checked : box12112_25_gram16.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram15_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram16_run (by decide +kernel)

private def box12112_25_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram15_right.bind (run row12112Orientation.signs 7 0x9285956353829562653292712130))).map Grid.toRows)
private def box12112_25_gram17_run0 : Option (Grid 12) := box12112_25_gram17_run0Rows.map Grid.ofRows
private theorem box12112_25_gram17_run0_eq : (box12112_25_gram15_right.bind (run row12112Orientation.signs 7 0x9285956353829562653292712130)) = box12112_25_gram17_run0 := by decide +kernel

private theorem box12112_25_gram17_run : box12112_25_gram15_right.bind (run row12112Orientation.signs 7 0x9285956353829562653292712130) = box12112_25_gram17_run0 :=
  box12112_25_gram17_run0_eq

def box12112_25_gram17 : Tree 12 := .close 7 0x9285956353829562653292712130
private theorem box12112_25_gram17_checked : box12112_25_gram17.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram15_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram17_run (by decide +kernel)

def box12112_25_gram15 : Tree 12 := .split 6 0x936595826582917292868632 2 3 (37729566680398) box12112_25_gram16 box12112_25_gram17
private theorem box12112_25_gram15_checked : box12112_25_gram15.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram13_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram15_run box12112_25_gram15_left_eq box12112_25_gram15_right_eq box12112_25_gram16_checked box12112_25_gram17_checked

def box12112_25_gram13 : Tree 12 := .split 4 0x9582936292868632 3 6 (-86575294185393) box12112_25_gram14 box12112_25_gram15
private theorem box12112_25_gram13_checked : box12112_25_gram13.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram11_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram13_run box12112_25_gram13_left_eq box12112_25_gram13_right_eq box12112_25_gram14_checked box12112_25_gram15_checked

def box12112_25_gram11 : Tree 12 := .split 4 0x9271728365322130 2 8 (-129726510654600) box12112_25_gram12 box12112_25_gram13
private theorem box12112_25_gram11_checked : box12112_25_gram11.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram10_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram11_run box12112_25_gram11_left_eq box12112_25_gram11_right_eq box12112_25_gram12_checked box12112_25_gram13_checked

private def box12112_25_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram10_right.bind (run row12112Orientation.signs 15 0x928595636592958295629362927172969286768372838632653292712130))).map Grid.toRows)
private def box12112_25_gram18_run0 : Option (Grid 12) := box12112_25_gram18_run0Rows.map Grid.ofRows
private theorem box12112_25_gram18_run0_eq : (box12112_25_gram10_right.bind (run row12112Orientation.signs 15 0x928595636592958295629362927172969286768372838632653292712130)) = box12112_25_gram18_run0 := by decide +kernel

private theorem box12112_25_gram18_run : box12112_25_gram10_right.bind (run row12112Orientation.signs 15 0x928595636592958295629362927172969286768372838632653292712130) = box12112_25_gram18_run0 :=
  box12112_25_gram18_run0_eq

def box12112_25_gram18 : Tree 12 := .close 15 0x928595636592958295629362927172969286768372838632653292712130
private theorem box12112_25_gram18_checked : box12112_25_gram18.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram10_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram18_run (by decide +kernel)

def box12112_25_gram10 : Tree 12 := .split 2 0x86737263 2 3 (48324149009719) box12112_25_gram11 box12112_25_gram18
private theorem box12112_25_gram10_checked : box12112_25_gram10.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram8_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram10_run box12112_25_gram10_left_eq box12112_25_gram10_right_eq box12112_25_gram11_checked box12112_25_gram18_checked

def box12112_25_gram8 : Tree 12 := .split 0 0x0 3 6 (-98381927949954) box12112_25_gram9 box12112_25_gram10
private theorem box12112_25_gram8_checked : box12112_25_gram8.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram6_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram8_run box12112_25_gram8_left_eq box12112_25_gram8_right_eq box12112_25_gram9_checked box12112_25_gram10_checked

def box12112_25_gram6 : Tree 12 := .split 3 0x728360322130 2 8 (-146674979048728) box12112_25_gram7 box12112_25_gram8
private theorem box12112_25_gram6_checked : box12112_25_gram6.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram5_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram6_run box12112_25_gram6_left_eq box12112_25_gram6_right_eq box12112_25_gram7_checked box12112_25_gram8_checked

private def box12112_25_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram5_right.bind (run row12112Orientation.signs 9 0x729692767683728372638632927121306320))).map Grid.toRows)
private def box12112_25_gram19_run0 : Option (Grid 12) := box12112_25_gram19_run0Rows.map Grid.ofRows
private theorem box12112_25_gram19_run0_eq : (box12112_25_gram5_right.bind (run row12112Orientation.signs 9 0x729692767683728372638632927121306320)) = box12112_25_gram19_run0 := by decide +kernel

private theorem box12112_25_gram19_run : box12112_25_gram5_right.bind (run row12112Orientation.signs 9 0x729692767683728372638632927121306320) = box12112_25_gram19_run0 :=
  box12112_25_gram19_run0_eq

def box12112_25_gram19 : Tree 12 := .close 9 0x729692767683728372638632927121306320
private theorem box12112_25_gram19_checked : box12112_25_gram19.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram5_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram19_run (by decide +kernel)

def box12112_25_gram5 : Tree 12 := .split 1 0x7263 2 3 (69513313668360) box12112_25_gram6 box12112_25_gram19
private theorem box12112_25_gram5_checked : box12112_25_gram5.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram3_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram5_run box12112_25_gram5_left_eq box12112_25_gram5_right_eq box12112_25_gram6_checked box12112_25_gram19_checked

def box12112_25_gram3 : Tree 12 := .split 1 0x7283 3 6 (-121995195479076) box12112_25_gram4 box12112_25_gram5
private theorem box12112_25_gram3_checked : box12112_25_gram3.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram2_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram3_run box12112_25_gram3_left_eq box12112_25_gram3_right_eq box12112_25_gram4_checked box12112_25_gram5_checked

private theorem box12112_25_gram20_run : box12112_25_gram2_right.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram2_right :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram2_right

private def box12112_25_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram2_right 0 0 3 6 (-121995195479076) false).map Grid.toRows)
private def box12112_25_gram20_left : Option (Grid 12) := box12112_25_gram20_leftRows.map Grid.ofRows
private theorem box12112_25_gram20_left_eq : splitChild? row12112Orientation.signs box12112_25_gram2_right 0 0 3 6 (-121995195479076) false = box12112_25_gram20_left := by decide +kernel

private def box12112_25_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram2_right 0 0 3 6 (-121995195479076) true).map Grid.toRows)
private def box12112_25_gram20_right : Option (Grid 12) := box12112_25_gram20_rightRows.map Grid.ofRows
private theorem box12112_25_gram20_right_eq : splitChild? row12112Orientation.signs box12112_25_gram2_right 0 0 3 6 (-121995195479076) true = box12112_25_gram20_right := by decide +kernel

private def box12112_25_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram20_left.bind (run row12112Orientation.signs 19 0xb873326086302130b376a2b57683b56265326032326086306032326086736173b26360323260))).map Grid.toRows)
private def box12112_25_gram21_run0 : Option (Grid 12) := box12112_25_gram21_run0Rows.map Grid.ofRows
private theorem box12112_25_gram21_run0_eq : (box12112_25_gram20_left.bind (run row12112Orientation.signs 19 0xb873326086302130b376a2b57683b56265326032326086306032326086736173b26360323260)) = box12112_25_gram21_run0 := by decide +kernel

private theorem box12112_25_gram21_run : box12112_25_gram20_left.bind (run row12112Orientation.signs 19 0xb873326086302130b376a2b57683b56265326032326086306032326086736173b26360323260) = box12112_25_gram21_run0 :=
  box12112_25_gram21_run0_eq

private def box12112_25_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram21_run0 0 0 2 8 (-69956513305775) false).map Grid.toRows)
private def box12112_25_gram21_left : Option (Grid 12) := box12112_25_gram21_leftRows.map Grid.ofRows
private theorem box12112_25_gram21_left_eq : splitChild? row12112Orientation.signs box12112_25_gram21_run0 0 0 2 8 (-69956513305775) false = box12112_25_gram21_left := by decide +kernel

private def box12112_25_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram21_run0 0 0 2 8 (-69956513305775) true).map Grid.toRows)
private def box12112_25_gram21_right : Option (Grid 12) := box12112_25_gram21_rightRows.map Grid.ofRows
private theorem box12112_25_gram21_right_eq : splitChild? row12112Orientation.signs box12112_25_gram21_run0 0 0 2 8 (-69956513305775) true = box12112_25_gram21_right := by decide +kernel

private def box12112_25_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram21_left.bind (run row12112Orientation.signs 9 0x639886739362639892868673639893768632))).map Grid.toRows)
private def box12112_25_gram22_run0 : Option (Grid 12) := box12112_25_gram22_run0Rows.map Grid.ofRows
private theorem box12112_25_gram22_run0_eq : (box12112_25_gram21_left.bind (run row12112Orientation.signs 9 0x639886739362639892868673639893768632)) = box12112_25_gram22_run0 := by decide +kernel

private theorem box12112_25_gram22_run : box12112_25_gram21_left.bind (run row12112Orientation.signs 9 0x639886739362639892868673639893768632) = box12112_25_gram22_run0 :=
  box12112_25_gram22_run0_eq

def box12112_25_gram22 : Tree 12 := .close 9 0x639886739362639892868673639893768632
private theorem box12112_25_gram22_checked : box12112_25_gram22.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram21_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram22_run (by decide +kernel)

private def box12112_25_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram21_right.bind (run row12112Orientation.signs 32 0x84324281432142104081843143214310421040812180813080738163865281706130639865b3706386526398b38765b3b87386526398b38765b3b873936286526398b38792b6b98565b3b87384a295829362b38792b6b9854285b852a852))).map Grid.toRows)
private def box12112_25_gram23_run0 : Option (Grid 12) := box12112_25_gram23_run0Rows.map Grid.ofRows
private theorem box12112_25_gram23_run0_eq : (box12112_25_gram21_right.bind (run row12112Orientation.signs 32 0x84324281432142104081843143214310421040812180813080738163865281706130639865b3706386526398b38765b3b87386526398b38765b3b873936286526398b38792b6b98565b3b87384a295829362b38792b6b9854285b852a852)) = box12112_25_gram23_run0 := by decide +kernel

private def box12112_25_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram23_run0.bind (run row12112Orientation.signs 15 0x843242814321421040818431432143104210408121808130807381638652))).map Grid.toRows)
private def box12112_25_gram23_run32 : Option (Grid 12) := box12112_25_gram23_run32Rows.map Grid.ofRows
private theorem box12112_25_gram23_run32_eq : (box12112_25_gram23_run0.bind (run row12112Orientation.signs 15 0x843242814321421040818431432143104210408121808130807381638652)) = box12112_25_gram23_run32 := by decide +kernel

private theorem box12112_25_gram23_run : box12112_25_gram21_right.bind (run row12112Orientation.signs 47 0x84324281432142104081843143214310421040812180813080738163865281706130639865b3706386526398b38765b3b87386526398b38765b3b873936286526398b38792b6b98565b3b87384a295829362b38792b6b9854285b852a852) = box12112_25_gram23_run32 :=
  run_from_eq row12112Orientation.signs 32 15 0x84324281432142104081843143214310421040812180813080738163865281706130639865b3706386526398b38765b3b87386526398b38765b3b873936286526398b38792b6b98565b3b87384a295829362b38792b6b9854285b852a852 box12112_25_gram23_run0_eq (box12112_25_gram23_run32_eq)

def box12112_25_gram23 : Tree 12 := .close 47 0x84324281432142104081843143214310421040812180813080738163865281706130639865b3706386526398b38765b3b87386526398b38765b3b873936286526398b38792b6b98565b3b87384a295829362b38792b6b9854285b852a852
private theorem box12112_25_gram23_checked : box12112_25_gram23.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram21_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram23_run (by decide +kernel)

def box12112_25_gram21 : Tree 12 := .split 19 0xb873326086302130b376a2b57683b56265326032326086306032326086736173b26360323260 2 8 (-69956513305775) box12112_25_gram22 box12112_25_gram23
private theorem box12112_25_gram21_checked : box12112_25_gram21.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram20_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram21_run box12112_25_gram21_left_eq box12112_25_gram21_right_eq box12112_25_gram22_checked box12112_25_gram23_checked

private def box12112_25_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram20_right.bind (run row12112Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12112_25_gram24_run0 : Option (Grid 12) := box12112_25_gram24_run0Rows.map Grid.ofRows
private theorem box12112_25_gram24_run0_eq : (box12112_25_gram20_right.bind (run row12112Orientation.signs 1 0x7263)) = box12112_25_gram24_run0 := by decide +kernel

private theorem box12112_25_gram24_run : box12112_25_gram20_right.bind (run row12112Orientation.signs 1 0x7263) = box12112_25_gram24_run0 :=
  box12112_25_gram24_run0_eq

private def box12112_25_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram24_run0 0 0 2 8 (-69956513305775) false).map Grid.toRows)
private def box12112_25_gram24_left : Option (Grid 12) := box12112_25_gram24_leftRows.map Grid.ofRows
private theorem box12112_25_gram24_left_eq : splitChild? row12112Orientation.signs box12112_25_gram24_run0 0 0 2 8 (-69956513305775) false = box12112_25_gram24_left := by decide +kernel

private def box12112_25_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram24_run0 0 0 2 8 (-69956513305775) true).map Grid.toRows)
private def box12112_25_gram24_right : Option (Grid 12) := box12112_25_gram24_rightRows.map Grid.ofRows
private theorem box12112_25_gram24_right_eq : splitChild? row12112Orientation.signs box12112_25_gram24_run0 0 0 2 8 (-69956513305775) true = box12112_25_gram24_right := by decide +kernel

private theorem box12112_25_gram25_run : box12112_25_gram24_left.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram24_left :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram24_left

private def box12112_25_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram24_left 0 0 2 3 (69513313668360) false).map Grid.toRows)
private def box12112_25_gram25_left : Option (Grid 12) := box12112_25_gram25_leftRows.map Grid.ofRows
private theorem box12112_25_gram25_left_eq : splitChild? row12112Orientation.signs box12112_25_gram24_left 0 0 2 3 (69513313668360) false = box12112_25_gram25_left := by decide +kernel

private def box12112_25_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram24_left 0 0 2 3 (69513313668360) true).map Grid.toRows)
private def box12112_25_gram25_right : Option (Grid 12) := box12112_25_gram25_rightRows.map Grid.ofRows
private theorem box12112_25_gram25_right_eq : splitChild? row12112Orientation.signs box12112_25_gram24_left 0 0 2 3 (69513313668360) true = box12112_25_gram25_right := by decide +kernel

private theorem box12112_25_gram26_run : box12112_25_gram25_left.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram25_left :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram25_left

private def box12112_25_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram25_left 0 0 3 6 (-98381927949954) false).map Grid.toRows)
private def box12112_25_gram26_left : Option (Grid 12) := box12112_25_gram26_leftRows.map Grid.ofRows
private theorem box12112_25_gram26_left_eq : splitChild? row12112Orientation.signs box12112_25_gram25_left 0 0 3 6 (-98381927949954) false = box12112_25_gram26_left := by decide +kernel

private def box12112_25_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram25_left 0 0 3 6 (-98381927949954) true).map Grid.toRows)
private def box12112_25_gram26_right : Option (Grid 12) := box12112_25_gram26_rightRows.map Grid.ofRows
private theorem box12112_25_gram26_right_eq : splitChild? row12112Orientation.signs box12112_25_gram25_left 0 0 3 6 (-98381927949954) true = box12112_25_gram26_right := by decide +kernel

private def box12112_25_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram26_left.bind (run row12112Orientation.signs 4 0x92b676838673b263))).map Grid.toRows)
private def box12112_25_gram27_run0 : Option (Grid 12) := box12112_25_gram27_run0Rows.map Grid.ofRows
private theorem box12112_25_gram27_run0_eq : (box12112_25_gram26_left.bind (run row12112Orientation.signs 4 0x92b676838673b263)) = box12112_25_gram27_run0 := by decide +kernel

private theorem box12112_25_gram27_run : box12112_25_gram26_left.bind (run row12112Orientation.signs 4 0x92b676838673b263) = box12112_25_gram27_run0 :=
  box12112_25_gram27_run0_eq

private def box12112_25_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram27_run0 0 0 2 8 (-91367277783123) false).map Grid.toRows)
private def box12112_25_gram27_left : Option (Grid 12) := box12112_25_gram27_leftRows.map Grid.ofRows
private theorem box12112_25_gram27_left_eq : splitChild? row12112Orientation.signs box12112_25_gram27_run0 0 0 2 8 (-91367277783123) false = box12112_25_gram27_left := by decide +kernel

private def box12112_25_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram27_run0 0 0 2 8 (-91367277783123) true).map Grid.toRows)
private def box12112_25_gram27_right : Option (Grid 12) := box12112_25_gram27_rightRows.map Grid.ofRows
private theorem box12112_25_gram27_right_eq : splitChild? row12112Orientation.signs box12112_25_gram27_run0 0 0 2 8 (-91367277783123) true = box12112_25_gram27_right := by decide +kernel

private def box12112_25_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram27_left.bind (run row12112Orientation.signs 2 0x72836582))).map Grid.toRows)
private def box12112_25_gram28_run0 : Option (Grid 12) := box12112_25_gram28_run0Rows.map Grid.ofRows
private theorem box12112_25_gram28_run0_eq : (box12112_25_gram27_left.bind (run row12112Orientation.signs 2 0x72836582)) = box12112_25_gram28_run0 := by decide +kernel

private theorem box12112_25_gram28_run : box12112_25_gram27_left.bind (run row12112Orientation.signs 2 0x72836582) = box12112_25_gram28_run0 :=
  box12112_25_gram28_run0_eq

private def box12112_25_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram28_run0 0 0 2 3 (48324149009719) false).map Grid.toRows)
private def box12112_25_gram28_left : Option (Grid 12) := box12112_25_gram28_leftRows.map Grid.ofRows
private theorem box12112_25_gram28_left_eq : splitChild? row12112Orientation.signs box12112_25_gram28_run0 0 0 2 3 (48324149009719) false = box12112_25_gram28_left := by decide +kernel

private def box12112_25_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram28_run0 0 0 2 3 (48324149009719) true).map Grid.toRows)
private def box12112_25_gram28_right : Option (Grid 12) := box12112_25_gram28_rightRows.map Grid.ofRows
private theorem box12112_25_gram28_right_eq : splitChild? row12112Orientation.signs box12112_25_gram28_run0 0 0 2 3 (48324149009719) true = box12112_25_gram28_right := by decide +kernel

private def box12112_25_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram28_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_25_gram29_run0 : Option (Grid 12) := box12112_25_gram29_run0Rows.map Grid.ofRows
private theorem box12112_25_gram29_run0_eq : (box12112_25_gram28_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_25_gram29_run0 := by decide +kernel

private theorem box12112_25_gram29_run : box12112_25_gram28_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_25_gram29_run0 :=
  box12112_25_gram29_run0_eq

private def box12112_25_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram29_run0 0 0 3 6 (-110188561714515) false).map Grid.toRows)
private def box12112_25_gram29_left : Option (Grid 12) := box12112_25_gram29_leftRows.map Grid.ofRows
private theorem box12112_25_gram29_left_eq : splitChild? row12112Orientation.signs box12112_25_gram29_run0 0 0 3 6 (-110188561714515) false = box12112_25_gram29_left := by decide +kernel

private def box12112_25_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram29_run0 0 0 3 6 (-110188561714515) true).map Grid.toRows)
private def box12112_25_gram29_right : Option (Grid 12) := box12112_25_gram29_rightRows.map Grid.ofRows
private theorem box12112_25_gram29_right_eq : splitChild? row12112Orientation.signs box12112_25_gram29_run0 0 0 3 6 (-110188561714515) true = box12112_25_gram29_right := by decide +kernel

private def box12112_25_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram29_left.bind (run row12112Orientation.signs 10 0x3298927693659582658293629286768386738632))).map Grid.toRows)
private def box12112_25_gram30_run0 : Option (Grid 12) := box12112_25_gram30_run0Rows.map Grid.ofRows
private theorem box12112_25_gram30_run0_eq : (box12112_25_gram29_left.bind (run row12112Orientation.signs 10 0x3298927693659582658293629286768386738632)) = box12112_25_gram30_run0 := by decide +kernel

private theorem box12112_25_gram30_run : box12112_25_gram29_left.bind (run row12112Orientation.signs 10 0x3298927693659582658293629286768386738632) = box12112_25_gram30_run0 :=
  box12112_25_gram30_run0_eq

def box12112_25_gram30 : Tree 12 := .close 10 0x3298927693659582658293629286768386738632
private theorem box12112_25_gram30_checked : box12112_25_gram30.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram29_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram30_run (by decide +kernel)

private def box12112_25_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram29_right.bind (run row12112Orientation.signs 7 0x6398936595829362928686326532))).map Grid.toRows)
private def box12112_25_gram31_run0 : Option (Grid 12) := box12112_25_gram31_run0Rows.map Grid.ofRows
private theorem box12112_25_gram31_run0_eq : (box12112_25_gram29_right.bind (run row12112Orientation.signs 7 0x6398936595829362928686326532)) = box12112_25_gram31_run0 := by decide +kernel

private theorem box12112_25_gram31_run : box12112_25_gram29_right.bind (run row12112Orientation.signs 7 0x6398936595829362928686326532) = box12112_25_gram31_run0 :=
  box12112_25_gram31_run0_eq

def box12112_25_gram31 : Tree 12 := .close 7 0x6398936595829362928686326532
private theorem box12112_25_gram31_checked : box12112_25_gram31.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram29_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram31_run (by decide +kernel)

def box12112_25_gram29 : Tree 12 := .split 1 0x7283 3 6 (-110188561714515) box12112_25_gram30 box12112_25_gram31
private theorem box12112_25_gram29_checked : box12112_25_gram29.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram28_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram29_run box12112_25_gram29_left_eq box12112_25_gram29_right_eq box12112_25_gram30_checked box12112_25_gram31_checked

private def box12112_25_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram28_right.bind (run row12112Orientation.signs 14 0x95639582938295629362927163989286728393628632653292712130))).map Grid.toRows)
private def box12112_25_gram32_run0 : Option (Grid 12) := box12112_25_gram32_run0Rows.map Grid.ofRows
private theorem box12112_25_gram32_run0_eq : (box12112_25_gram28_right.bind (run row12112Orientation.signs 14 0x95639582938295629362927163989286728393628632653292712130)) = box12112_25_gram32_run0 := by decide +kernel

private theorem box12112_25_gram32_run : box12112_25_gram28_right.bind (run row12112Orientation.signs 14 0x95639582938295629362927163989286728393628632653292712130) = box12112_25_gram32_run0 :=
  box12112_25_gram32_run0_eq

def box12112_25_gram32 : Tree 12 := .close 14 0x95639582938295629362927163989286728393628632653292712130
private theorem box12112_25_gram32_checked : box12112_25_gram32.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram28_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram32_run (by decide +kernel)

def box12112_25_gram28 : Tree 12 := .split 2 0x72836582 2 3 (48324149009719) box12112_25_gram29 box12112_25_gram32
private theorem box12112_25_gram28_checked : box12112_25_gram28.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram27_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram28_run box12112_25_gram28_left_eq box12112_25_gram28_right_eq box12112_25_gram29_checked box12112_25_gram32_checked

private def box12112_25_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram27_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_25_gram33_run0 : Option (Grid 12) := box12112_25_gram33_run0Rows.map Grid.ofRows
private theorem box12112_25_gram33_run0_eq : (box12112_25_gram27_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_25_gram33_run0 := by decide +kernel

private theorem box12112_25_gram33_run : box12112_25_gram27_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_25_gram33_run0 :=
  box12112_25_gram33_run0_eq

private def box12112_25_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram33_run0 0 0 2 3 (48324149009719) false).map Grid.toRows)
private def box12112_25_gram33_left : Option (Grid 12) := box12112_25_gram33_leftRows.map Grid.ofRows
private theorem box12112_25_gram33_left_eq : splitChild? row12112Orientation.signs box12112_25_gram33_run0 0 0 2 3 (48324149009719) false = box12112_25_gram33_left := by decide +kernel

private def box12112_25_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram33_run0 0 0 2 3 (48324149009719) true).map Grid.toRows)
private def box12112_25_gram33_right : Option (Grid 12) := box12112_25_gram33_rightRows.map Grid.ofRows
private theorem box12112_25_gram33_right_eq : splitChild? row12112Orientation.signs box12112_25_gram33_run0 0 0 2 3 (48324149009719) true = box12112_25_gram33_right := by decide +kernel

private def box12112_25_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram33_left.bind (run row12112Orientation.signs 28 0x4396938464838463648243828432438242818431423143104210403143104381403181324381218081328163617261307283863260322130))).map Grid.toRows)
private def box12112_25_gram34_run0 : Option (Grid 12) := box12112_25_gram34_run0Rows.map Grid.ofRows
private theorem box12112_25_gram34_run0_eq : (box12112_25_gram33_left.bind (run row12112Orientation.signs 28 0x4396938464838463648243828432438242818431423143104210403143104381403181324381218081328163617261307283863260322130)) = box12112_25_gram34_run0 := by decide +kernel

private theorem box12112_25_gram34_run : box12112_25_gram33_left.bind (run row12112Orientation.signs 28 0x4396938464838463648243828432438242818431423143104210403143104381403181324381218081328163617261307283863260322130) = box12112_25_gram34_run0 :=
  box12112_25_gram34_run0_eq

def box12112_25_gram34 : Tree 12 := .close 28 0x4396938464838463648243828432438242818431423143104210403143104381403181324381218081328163617261307283863260322130
private theorem box12112_25_gram34_checked : box12112_25_gram34.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram33_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram34_run (by decide +kernel)

private def box12112_25_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram33_right.bind (run row12112Orientation.signs 18 0x986386929382863263989287829672969283936292719286768372839182863281322130))).map Grid.toRows)
private def box12112_25_gram35_run0 : Option (Grid 12) := box12112_25_gram35_run0Rows.map Grid.ofRows
private theorem box12112_25_gram35_run0_eq : (box12112_25_gram33_right.bind (run row12112Orientation.signs 18 0x986386929382863263989287829672969283936292719286768372839182863281322130)) = box12112_25_gram35_run0 := by decide +kernel

private theorem box12112_25_gram35_run : box12112_25_gram33_right.bind (run row12112Orientation.signs 18 0x986386929382863263989287829672969283936292719286768372839182863281322130) = box12112_25_gram35_run0 :=
  box12112_25_gram35_run0_eq

def box12112_25_gram35 : Tree 12 := .close 18 0x986386929382863263989287829672969283936292719286768372839182863281322130
private theorem box12112_25_gram35_checked : box12112_25_gram35.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram33_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram35_run (by decide +kernel)

def box12112_25_gram33 : Tree 12 := .split 1 0x4285 2 3 (48324149009719) box12112_25_gram34 box12112_25_gram35
private theorem box12112_25_gram33_checked : box12112_25_gram33.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram27_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram33_run box12112_25_gram33_left_eq box12112_25_gram33_right_eq box12112_25_gram34_checked box12112_25_gram35_checked

def box12112_25_gram27 : Tree 12 := .split 4 0x92b676838673b263 2 8 (-91367277783123) box12112_25_gram28 box12112_25_gram33
private theorem box12112_25_gram27_checked : box12112_25_gram27.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram26_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram27_run box12112_25_gram27_left_eq box12112_25_gram27_right_eq box12112_25_gram28_checked box12112_25_gram33_checked

private def box12112_25_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram26_right.bind (run row12112Orientation.signs 1 0x8673))).map Grid.toRows)
private def box12112_25_gram36_run0 : Option (Grid 12) := box12112_25_gram36_run0Rows.map Grid.ofRows
private theorem box12112_25_gram36_run0_eq : (box12112_25_gram26_right.bind (run row12112Orientation.signs 1 0x8673)) = box12112_25_gram36_run0 := by decide +kernel

private theorem box12112_25_gram36_run : box12112_25_gram26_right.bind (run row12112Orientation.signs 1 0x8673) = box12112_25_gram36_run0 :=
  box12112_25_gram36_run0_eq

private def box12112_25_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram36_run0 0 0 2 8 (-91367277783123) false).map Grid.toRows)
private def box12112_25_gram36_left : Option (Grid 12) := box12112_25_gram36_leftRows.map Grid.ofRows
private theorem box12112_25_gram36_left_eq : splitChild? row12112Orientation.signs box12112_25_gram36_run0 0 0 2 8 (-91367277783123) false = box12112_25_gram36_left := by decide +kernel

private def box12112_25_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram36_run0 0 0 2 8 (-91367277783123) true).map Grid.toRows)
private def box12112_25_gram36_right : Option (Grid 12) := box12112_25_gram36_rightRows.map Grid.ofRows
private theorem box12112_25_gram36_right_eq : splitChild? row12112Orientation.signs box12112_25_gram36_run0 0 0 2 8 (-91367277783123) true = box12112_25_gram36_right := by decide +kernel

private theorem box12112_25_gram37_run : box12112_25_gram36_left.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram36_left :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram36_left

private def box12112_25_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram36_left 0 0 2 3 (48324149009719) false).map Grid.toRows)
private def box12112_25_gram37_left : Option (Grid 12) := box12112_25_gram37_leftRows.map Grid.ofRows
private theorem box12112_25_gram37_left_eq : splitChild? row12112Orientation.signs box12112_25_gram36_left 0 0 2 3 (48324149009719) false = box12112_25_gram37_left := by decide +kernel

private def box12112_25_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram36_left 0 0 2 3 (48324149009719) true).map Grid.toRows)
private def box12112_25_gram37_right : Option (Grid 12) := box12112_25_gram37_rightRows.map Grid.ofRows
private theorem box12112_25_gram37_right_eq : splitChild? row12112Orientation.signs box12112_25_gram36_left 0 0 2 3 (48324149009719) true = box12112_25_gram37_right := by decide +kernel

private def box12112_25_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram37_left.bind (run row12112Orientation.signs 3 0x928772835382))).map Grid.toRows)
private def box12112_25_gram38_run0 : Option (Grid 12) := box12112_25_gram38_run0Rows.map Grid.ofRows
private theorem box12112_25_gram38_run0_eq : (box12112_25_gram37_left.bind (run row12112Orientation.signs 3 0x928772835382)) = box12112_25_gram38_run0 := by decide +kernel

private theorem box12112_25_gram38_run : box12112_25_gram37_left.bind (run row12112Orientation.signs 3 0x928772835382) = box12112_25_gram38_run0 :=
  box12112_25_gram38_run0_eq

private def box12112_25_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram38_run0 0 0 3 6 (-86575294185393) false).map Grid.toRows)
private def box12112_25_gram38_left : Option (Grid 12) := box12112_25_gram38_leftRows.map Grid.ofRows
private theorem box12112_25_gram38_left_eq : splitChild? row12112Orientation.signs box12112_25_gram38_run0 0 0 3 6 (-86575294185393) false = box12112_25_gram38_left := by decide +kernel

private def box12112_25_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram38_run0 0 0 3 6 (-86575294185393) true).map Grid.toRows)
private def box12112_25_gram38_right : Option (Grid 12) := box12112_25_gram38_rightRows.map Grid.ofRows
private theorem box12112_25_gram38_right_eq : splitChild? row12112Orientation.signs box12112_25_gram38_run0 0 0 3 6 (-86575294185393) true = box12112_25_gram38_right := by decide +kernel

private def box12112_25_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram38_left.bind (run row12112Orientation.signs 9 0x639886326398936595829362928686326532))).map Grid.toRows)
private def box12112_25_gram39_run0 : Option (Grid 12) := box12112_25_gram39_run0Rows.map Grid.ofRows
private theorem box12112_25_gram39_run0_eq : (box12112_25_gram38_left.bind (run row12112Orientation.signs 9 0x639886326398936595829362928686326532)) = box12112_25_gram39_run0 := by decide +kernel

private theorem box12112_25_gram39_run : box12112_25_gram38_left.bind (run row12112Orientation.signs 9 0x639886326398936595829362928686326532) = box12112_25_gram39_run0 :=
  box12112_25_gram39_run0_eq

def box12112_25_gram39 : Tree 12 := .close 9 0x639886326398936595829362928686326532
private theorem box12112_25_gram39_checked : box12112_25_gram39.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram38_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram39_run (by decide +kernel)

private def box12112_25_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram38_right.bind (run row12112Orientation.signs 2 0x93626532))).map Grid.toRows)
private def box12112_25_gram40_run0 : Option (Grid 12) := box12112_25_gram40_run0Rows.map Grid.ofRows
private theorem box12112_25_gram40_run0_eq : (box12112_25_gram38_right.bind (run row12112Orientation.signs 2 0x93626532)) = box12112_25_gram40_run0 := by decide +kernel

private theorem box12112_25_gram40_run : box12112_25_gram38_right.bind (run row12112Orientation.signs 2 0x93626532) = box12112_25_gram40_run0 :=
  box12112_25_gram40_run0_eq

private def box12112_25_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram40_run0 0 0 2 8 (-102072660021797) false).map Grid.toRows)
private def box12112_25_gram40_left : Option (Grid 12) := box12112_25_gram40_leftRows.map Grid.ofRows
private theorem box12112_25_gram40_left_eq : splitChild? row12112Orientation.signs box12112_25_gram40_run0 0 0 2 8 (-102072660021797) false = box12112_25_gram40_left := by decide +kernel

private def box12112_25_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram40_run0 0 0 2 8 (-102072660021797) true).map Grid.toRows)
private def box12112_25_gram40_right : Option (Grid 12) := box12112_25_gram40_rightRows.map Grid.ofRows
private theorem box12112_25_gram40_right_eq : splitChild? row12112Orientation.signs box12112_25_gram40_run0 0 0 2 8 (-102072660021797) true = box12112_25_gram40_right := by decide +kernel

private def box12112_25_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram40_left.bind (run row12112Orientation.signs 7 0x8296928692859563658253828632))).map Grid.toRows)
private def box12112_25_gram41_run0 : Option (Grid 12) := box12112_25_gram41_run0Rows.map Grid.ofRows
private theorem box12112_25_gram41_run0_eq : (box12112_25_gram40_left.bind (run row12112Orientation.signs 7 0x8296928692859563658253828632)) = box12112_25_gram41_run0 := by decide +kernel

private theorem box12112_25_gram41_run : box12112_25_gram40_left.bind (run row12112Orientation.signs 7 0x8296928692859563658253828632) = box12112_25_gram41_run0 :=
  box12112_25_gram41_run0_eq

def box12112_25_gram41 : Tree 12 := .close 7 0x8296928692859563658253828632
private theorem box12112_25_gram41_checked : box12112_25_gram41.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram40_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram41_run (by decide +kernel)

private def box12112_25_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram40_right.bind (run row12112Orientation.signs 12 0x986286328296928692769285768372839563658253828632))).map Grid.toRows)
private def box12112_25_gram42_run0 : Option (Grid 12) := box12112_25_gram42_run0Rows.map Grid.ofRows
private theorem box12112_25_gram42_run0_eq : (box12112_25_gram40_right.bind (run row12112Orientation.signs 12 0x986286328296928692769285768372839563658253828632)) = box12112_25_gram42_run0 := by decide +kernel

private theorem box12112_25_gram42_run : box12112_25_gram40_right.bind (run row12112Orientation.signs 12 0x986286328296928692769285768372839563658253828632) = box12112_25_gram42_run0 :=
  box12112_25_gram42_run0_eq

def box12112_25_gram42 : Tree 12 := .close 12 0x986286328296928692769285768372839563658253828632
private theorem box12112_25_gram42_checked : box12112_25_gram42.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram40_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram42_run (by decide +kernel)

def box12112_25_gram40 : Tree 12 := .split 2 0x93626532 2 8 (-102072660021797) box12112_25_gram41 box12112_25_gram42
private theorem box12112_25_gram40_checked : box12112_25_gram40.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram38_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram40_run box12112_25_gram40_left_eq box12112_25_gram40_right_eq box12112_25_gram41_checked box12112_25_gram42_checked

def box12112_25_gram38 : Tree 12 := .split 3 0x928772835382 3 6 (-86575294185393) box12112_25_gram39 box12112_25_gram40
private theorem box12112_25_gram38_checked : box12112_25_gram38.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram37_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram38_run box12112_25_gram38_left_eq box12112_25_gram38_right_eq box12112_25_gram39_checked box12112_25_gram40_checked

private def box12112_25_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram37_right.bind (run row12112Orientation.signs 12 0x927191828132816381737132613092867283863260322130))).map Grid.toRows)
private def box12112_25_gram43_run0 : Option (Grid 12) := box12112_25_gram43_run0Rows.map Grid.ofRows
private theorem box12112_25_gram43_run0_eq : (box12112_25_gram37_right.bind (run row12112Orientation.signs 12 0x927191828132816381737132613092867283863260322130)) = box12112_25_gram43_run0 := by decide +kernel

private theorem box12112_25_gram43_run : box12112_25_gram37_right.bind (run row12112Orientation.signs 12 0x927191828132816381737132613092867283863260322130) = box12112_25_gram43_run0 :=
  box12112_25_gram43_run0_eq

private def box12112_25_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram43_run0 0 0 3 6 (-86575294185393) false).map Grid.toRows)
private def box12112_25_gram43_left : Option (Grid 12) := box12112_25_gram43_leftRows.map Grid.ofRows
private theorem box12112_25_gram43_left_eq : splitChild? row12112Orientation.signs box12112_25_gram43_run0 0 0 3 6 (-86575294185393) false = box12112_25_gram43_left := by decide +kernel

private def box12112_25_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram43_run0 0 0 3 6 (-86575294185393) true).map Grid.toRows)
private def box12112_25_gram43_right : Option (Grid 12) := box12112_25_gram43_rightRows.map Grid.ofRows
private theorem box12112_25_gram43_right_eq : splitChild? row12112Orientation.signs box12112_25_gram43_run0 0 0 3 6 (-86575294185393) true = box12112_25_gram43_right := by decide +kernel

private def box12112_25_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram43_left.bind (run row12112Orientation.signs 14 0x92656593956392639582936265326398928686739562936286326532))).map Grid.toRows)
private def box12112_25_gram44_run0 : Option (Grid 12) := box12112_25_gram44_run0Rows.map Grid.ofRows
private theorem box12112_25_gram44_run0_eq : (box12112_25_gram43_left.bind (run row12112Orientation.signs 14 0x92656593956392639582936265326398928686739562936286326532)) = box12112_25_gram44_run0 := by decide +kernel

private theorem box12112_25_gram44_run : box12112_25_gram43_left.bind (run row12112Orientation.signs 14 0x92656593956392639582936265326398928686739562936286326532) = box12112_25_gram44_run0 :=
  box12112_25_gram44_run0_eq

def box12112_25_gram44 : Tree 12 := .close 14 0x92656593956392639582936265326398928686739562936286326532
private theorem box12112_25_gram44_checked : box12112_25_gram44.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram43_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram44_run (by decide +kernel)

private def box12112_25_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram43_right.bind (run row12112Orientation.signs 5 0x95629362928686326532))).map Grid.toRows)
private def box12112_25_gram45_run0 : Option (Grid 12) := box12112_25_gram45_run0Rows.map Grid.ofRows
private theorem box12112_25_gram45_run0_eq : (box12112_25_gram43_right.bind (run row12112Orientation.signs 5 0x95629362928686326532)) = box12112_25_gram45_run0 := by decide +kernel

private theorem box12112_25_gram45_run : box12112_25_gram43_right.bind (run row12112Orientation.signs 5 0x95629362928686326532) = box12112_25_gram45_run0 :=
  box12112_25_gram45_run0_eq

private def box12112_25_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram45_run0 0 0 2 8 (-102072660021797) false).map Grid.toRows)
private def box12112_25_gram45_left : Option (Grid 12) := box12112_25_gram45_leftRows.map Grid.ofRows
private theorem box12112_25_gram45_left_eq : splitChild? row12112Orientation.signs box12112_25_gram45_run0 0 0 2 8 (-102072660021797) false = box12112_25_gram45_left := by decide +kernel

private def box12112_25_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram45_run0 0 0 2 8 (-102072660021797) true).map Grid.toRows)
private def box12112_25_gram45_right : Option (Grid 12) := box12112_25_gram45_rightRows.map Grid.ofRows
private theorem box12112_25_gram45_right_eq : splitChild? row12112Orientation.signs box12112_25_gram45_run0 0 0 2 8 (-102072660021797) true = box12112_25_gram45_right := by decide +kernel

private def box12112_25_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram45_left.bind (run row12112Orientation.signs 8 0x92769285768372839563658253828632))).map Grid.toRows)
private def box12112_25_gram46_run0 : Option (Grid 12) := box12112_25_gram46_run0Rows.map Grid.ofRows
private theorem box12112_25_gram46_run0_eq : (box12112_25_gram45_left.bind (run row12112Orientation.signs 8 0x92769285768372839563658253828632)) = box12112_25_gram46_run0 := by decide +kernel

private theorem box12112_25_gram46_run : box12112_25_gram45_left.bind (run row12112Orientation.signs 8 0x92769285768372839563658253828632) = box12112_25_gram46_run0 :=
  box12112_25_gram46_run0_eq

def box12112_25_gram46 : Tree 12 := .close 8 0x92769285768372839563658253828632
private theorem box12112_25_gram46_checked : box12112_25_gram46.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram45_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram46_run (by decide +kernel)

private def box12112_25_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram45_right.bind (run row12112Orientation.signs 7 0x9286928595639582658253828632))).map Grid.toRows)
private def box12112_25_gram47_run0 : Option (Grid 12) := box12112_25_gram47_run0Rows.map Grid.ofRows
private theorem box12112_25_gram47_run0_eq : (box12112_25_gram45_right.bind (run row12112Orientation.signs 7 0x9286928595639582658253828632)) = box12112_25_gram47_run0 := by decide +kernel

private theorem box12112_25_gram47_run : box12112_25_gram45_right.bind (run row12112Orientation.signs 7 0x9286928595639582658253828632) = box12112_25_gram47_run0 :=
  box12112_25_gram47_run0_eq

def box12112_25_gram47 : Tree 12 := .close 7 0x9286928595639582658253828632
private theorem box12112_25_gram47_checked : box12112_25_gram47.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram45_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram47_run (by decide +kernel)

def box12112_25_gram45 : Tree 12 := .split 5 0x95629362928686326532 2 8 (-102072660021797) box12112_25_gram46 box12112_25_gram47
private theorem box12112_25_gram45_checked : box12112_25_gram45.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram43_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram45_run box12112_25_gram45_left_eq box12112_25_gram45_right_eq box12112_25_gram46_checked box12112_25_gram47_checked

def box12112_25_gram43 : Tree 12 := .split 12 0x927191828132816381737132613092867283863260322130 3 6 (-86575294185393) box12112_25_gram44 box12112_25_gram45
private theorem box12112_25_gram43_checked : box12112_25_gram43.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram37_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram43_run box12112_25_gram43_left_eq box12112_25_gram43_right_eq box12112_25_gram44_checked box12112_25_gram45_checked

def box12112_25_gram37 : Tree 12 := .split 0 0x0 2 3 (48324149009719) box12112_25_gram38 box12112_25_gram43
private theorem box12112_25_gram37_checked : box12112_25_gram37.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram36_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram37_run box12112_25_gram37_left_eq box12112_25_gram37_right_eq box12112_25_gram38_checked box12112_25_gram43_checked

private def box12112_25_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram36_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_25_gram48_run0 : Option (Grid 12) := box12112_25_gram48_run0Rows.map Grid.ofRows
private theorem box12112_25_gram48_run0_eq : (box12112_25_gram36_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_25_gram48_run0 := by decide +kernel

private theorem box12112_25_gram48_run : box12112_25_gram36_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_25_gram48_run0 :=
  box12112_25_gram48_run0_eq

private def box12112_25_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram48_run0 0 0 2 3 (48324149009719) false).map Grid.toRows)
private def box12112_25_gram48_left : Option (Grid 12) := box12112_25_gram48_leftRows.map Grid.ofRows
private theorem box12112_25_gram48_left_eq : splitChild? row12112Orientation.signs box12112_25_gram48_run0 0 0 2 3 (48324149009719) false = box12112_25_gram48_left := by decide +kernel

private def box12112_25_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram48_run0 0 0 2 3 (48324149009719) true).map Grid.toRows)
private def box12112_25_gram48_right : Option (Grid 12) := box12112_25_gram48_rightRows.map Grid.ofRows
private theorem box12112_25_gram48_right_eq : splitChild? row12112Orientation.signs box12112_25_gram48_run0 0 0 2 3 (48324149009719) true = box12112_25_gram48_right := by decide +kernel

private def box12112_25_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram48_left.bind (run row12112Orientation.signs 32 0x82646483428384638643648284328431431042818431423140314310421040314310813240314381218081322180816381535132516361326130512050628632653260322130))).map Grid.toRows)
private def box12112_25_gram49_run0 : Option (Grid 12) := box12112_25_gram49_run0Rows.map Grid.ofRows
private theorem box12112_25_gram49_run0_eq : (box12112_25_gram48_left.bind (run row12112Orientation.signs 32 0x82646483428384638643648284328431431042818431423140314310421040314310813240314381218081322180816381535132516361326130512050628632653260322130)) = box12112_25_gram49_run0 := by decide +kernel

private def box12112_25_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram49_run0.bind (run row12112Orientation.signs 3 0x826464834283))).map Grid.toRows)
private def box12112_25_gram49_run32 : Option (Grid 12) := box12112_25_gram49_run32Rows.map Grid.ofRows
private theorem box12112_25_gram49_run32_eq : (box12112_25_gram49_run0.bind (run row12112Orientation.signs 3 0x826464834283)) = box12112_25_gram49_run32 := by decide +kernel

private theorem box12112_25_gram49_run : box12112_25_gram48_left.bind (run row12112Orientation.signs 35 0x82646483428384638643648284328431431042818431423140314310421040314310813240314381218081322180816381535132516361326130512050628632653260322130) = box12112_25_gram49_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0x82646483428384638643648284328431431042818431423140314310421040314310813240314381218081322180816381535132516361326130512050628632653260322130 box12112_25_gram49_run0_eq (box12112_25_gram49_run32_eq)

def box12112_25_gram49 : Tree 12 := .close 35 0x82646483428384638643648284328431431042818431423140314310421040314310813240314381218081322180816381535132516361326130512050628632653260322130
private theorem box12112_25_gram49_checked : box12112_25_gram49.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram48_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram49_run (by decide +kernel)

private def box12112_25_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram48_right.bind (run row12112Orientation.signs 5 0x43819271728381322130))).map Grid.toRows)
private def box12112_25_gram50_run0 : Option (Grid 12) := box12112_25_gram50_run0Rows.map Grid.ofRows
private theorem box12112_25_gram50_run0_eq : (box12112_25_gram48_right.bind (run row12112Orientation.signs 5 0x43819271728381322130)) = box12112_25_gram50_run0 := by decide +kernel

private theorem box12112_25_gram50_run : box12112_25_gram48_right.bind (run row12112Orientation.signs 5 0x43819271728381322130) = box12112_25_gram50_run0 :=
  box12112_25_gram50_run0_eq

private def box12112_25_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram50_run0 0 0 3 6 (-86575294185393) false).map Grid.toRows)
private def box12112_25_gram50_left : Option (Grid 12) := box12112_25_gram50_leftRows.map Grid.ofRows
private theorem box12112_25_gram50_left_eq : splitChild? row12112Orientation.signs box12112_25_gram50_run0 0 0 3 6 (-86575294185393) false = box12112_25_gram50_left := by decide +kernel

private def box12112_25_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram50_run0 0 0 3 6 (-86575294185393) true).map Grid.toRows)
private def box12112_25_gram50_right : Option (Grid 12) := box12112_25_gram50_rightRows.map Grid.ofRows
private theorem box12112_25_gram50_right_eq : splitChild? row12112Orientation.signs box12112_25_gram50_run0 0 0 3 6 (-86575294185393) true = box12112_25_gram50_right := by decide +kernel

private def box12112_25_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram50_left.bind (run row12112Orientation.signs 7 0x8296926363989283936292868632))).map Grid.toRows)
private def box12112_25_gram51_run0 : Option (Grid 12) := box12112_25_gram51_run0Rows.map Grid.ofRows
private theorem box12112_25_gram51_run0_eq : (box12112_25_gram50_left.bind (run row12112Orientation.signs 7 0x8296926363989283936292868632)) = box12112_25_gram51_run0 := by decide +kernel

private theorem box12112_25_gram51_run : box12112_25_gram50_left.bind (run row12112Orientation.signs 7 0x8296926363989283936292868632) = box12112_25_gram51_run0 :=
  box12112_25_gram51_run0_eq

def box12112_25_gram51 : Tree 12 := .close 7 0x8296926363989283936292868632
private theorem box12112_25_gram51_checked : box12112_25_gram51.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram50_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram51_run (by decide +kernel)

private def box12112_25_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram50_right.bind (run row12112Orientation.signs 7 0x4310421092839362403192868632))).map Grid.toRows)
private def box12112_25_gram52_run0 : Option (Grid 12) := box12112_25_gram52_run0Rows.map Grid.ofRows
private theorem box12112_25_gram52_run0_eq : (box12112_25_gram50_right.bind (run row12112Orientation.signs 7 0x4310421092839362403192868632)) = box12112_25_gram52_run0 := by decide +kernel

private theorem box12112_25_gram52_run : box12112_25_gram50_right.bind (run row12112Orientation.signs 7 0x4310421092839362403192868632) = box12112_25_gram52_run0 :=
  box12112_25_gram52_run0_eq

private def box12112_25_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram52_run0 0 0 2 8 (-80661895544449) false).map Grid.toRows)
private def box12112_25_gram52_left : Option (Grid 12) := box12112_25_gram52_leftRows.map Grid.ofRows
private theorem box12112_25_gram52_left_eq : splitChild? row12112Orientation.signs box12112_25_gram52_run0 0 0 2 8 (-80661895544449) false = box12112_25_gram52_left := by decide +kernel

private def box12112_25_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram52_run0 0 0 2 8 (-80661895544449) true).map Grid.toRows)
private def box12112_25_gram52_right : Option (Grid 12) := box12112_25_gram52_rightRows.map Grid.ofRows
private theorem box12112_25_gram52_right_eq : splitChild? row12112Orientation.signs box12112_25_gram52_run0 0 0 2 8 (-80661895544449) true = box12112_25_gram52_right := by decide +kernel

private def box12112_25_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram52_left.bind (run row12112Orientation.signs 7 0x8296928595639582658253828632))).map Grid.toRows)
private def box12112_25_gram53_run0 : Option (Grid 12) := box12112_25_gram53_run0Rows.map Grid.ofRows
private theorem box12112_25_gram53_run0_eq : (box12112_25_gram52_left.bind (run row12112Orientation.signs 7 0x8296928595639582658253828632)) = box12112_25_gram53_run0 := by decide +kernel

private theorem box12112_25_gram53_run : box12112_25_gram52_left.bind (run row12112Orientation.signs 7 0x8296928595639582658253828632) = box12112_25_gram53_run0 :=
  box12112_25_gram53_run0_eq

def box12112_25_gram53 : Tree 12 := .close 7 0x8296928595639582658253828632
private theorem box12112_25_gram53_checked : box12112_25_gram53.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram52_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram53_run (by decide +kernel)

private def box12112_25_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram52_right.bind (run row12112Orientation.signs 5 0x84318421432142858132))).map Grid.toRows)
private def box12112_25_gram54_run0 : Option (Grid 12) := box12112_25_gram54_run0Rows.map Grid.ofRows
private theorem box12112_25_gram54_run0_eq : (box12112_25_gram52_right.bind (run row12112Orientation.signs 5 0x84318421432142858132)) = box12112_25_gram54_run0 := by decide +kernel

private theorem box12112_25_gram54_run : box12112_25_gram52_right.bind (run row12112Orientation.signs 5 0x84318421432142858132) = box12112_25_gram54_run0 :=
  box12112_25_gram54_run0_eq

def box12112_25_gram54 : Tree 12 := .close 5 0x84318421432142858132
private theorem box12112_25_gram54_checked : box12112_25_gram54.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram52_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram54_run (by decide +kernel)

def box12112_25_gram52 : Tree 12 := .split 7 0x4310421092839362403192868632 2 8 (-80661895544449) box12112_25_gram53 box12112_25_gram54
private theorem box12112_25_gram52_checked : box12112_25_gram52.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram50_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram52_run box12112_25_gram52_left_eq box12112_25_gram52_right_eq box12112_25_gram53_checked box12112_25_gram54_checked

def box12112_25_gram50 : Tree 12 := .split 5 0x43819271728381322130 3 6 (-86575294185393) box12112_25_gram51 box12112_25_gram52
private theorem box12112_25_gram50_checked : box12112_25_gram50.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram48_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram50_run box12112_25_gram50_left_eq box12112_25_gram50_right_eq box12112_25_gram51_checked box12112_25_gram52_checked

def box12112_25_gram48 : Tree 12 := .split 1 0x4285 2 3 (48324149009719) box12112_25_gram49 box12112_25_gram50
private theorem box12112_25_gram48_checked : box12112_25_gram48.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram36_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram48_run box12112_25_gram48_left_eq box12112_25_gram48_right_eq box12112_25_gram49_checked box12112_25_gram50_checked

def box12112_25_gram36 : Tree 12 := .split 1 0x8673 2 8 (-91367277783123) box12112_25_gram37 box12112_25_gram48
private theorem box12112_25_gram36_checked : box12112_25_gram36.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram26_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram36_run box12112_25_gram36_left_eq box12112_25_gram36_right_eq box12112_25_gram37_checked box12112_25_gram48_checked

def box12112_25_gram26 : Tree 12 := .split 0 0x0 3 6 (-98381927949954) box12112_25_gram27 box12112_25_gram36
private theorem box12112_25_gram26_checked : box12112_25_gram26.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram25_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram26_run box12112_25_gram26_left_eq box12112_25_gram26_right_eq box12112_25_gram27_checked box12112_25_gram36_checked

private def box12112_25_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram25_right.bind (run row12112Orientation.signs 9 0x213072836532326086737263863260326320))).map Grid.toRows)
private def box12112_25_gram55_run0 : Option (Grid 12) := box12112_25_gram55_run0Rows.map Grid.ofRows
private theorem box12112_25_gram55_run0_eq : (box12112_25_gram25_right.bind (run row12112Orientation.signs 9 0x213072836532326086737263863260326320)) = box12112_25_gram55_run0 := by decide +kernel

private theorem box12112_25_gram55_run : box12112_25_gram25_right.bind (run row12112Orientation.signs 9 0x213072836532326086737263863260326320) = box12112_25_gram55_run0 :=
  box12112_25_gram55_run0_eq

private def box12112_25_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram55_run0 0 0 2 8 (-91367277783123) false).map Grid.toRows)
private def box12112_25_gram55_left : Option (Grid 12) := box12112_25_gram55_leftRows.map Grid.ofRows
private theorem box12112_25_gram55_left_eq : splitChild? row12112Orientation.signs box12112_25_gram55_run0 0 0 2 8 (-91367277783123) false = box12112_25_gram55_left := by decide +kernel

private def box12112_25_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram55_run0 0 0 2 8 (-91367277783123) true).map Grid.toRows)
private def box12112_25_gram55_right : Option (Grid 12) := box12112_25_gram55_rightRows.map Grid.ofRows
private theorem box12112_25_gram55_right_eq : splitChild? row12112Orientation.signs box12112_25_gram55_run0 0 0 2 8 (-91367277783123) true = box12112_25_gram55_right := by decide +kernel

private def box12112_25_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram55_left.bind (run row12112Orientation.signs 8 0x72969286928595629271768372838632))).map Grid.toRows)
private def box12112_25_gram56_run0 : Option (Grid 12) := box12112_25_gram56_run0Rows.map Grid.ofRows
private theorem box12112_25_gram56_run0_eq : (box12112_25_gram55_left.bind (run row12112Orientation.signs 8 0x72969286928595629271768372838632)) = box12112_25_gram56_run0 := by decide +kernel

private theorem box12112_25_gram56_run : box12112_25_gram55_left.bind (run row12112Orientation.signs 8 0x72969286928595629271768372838632) = box12112_25_gram56_run0 :=
  box12112_25_gram56_run0_eq

def box12112_25_gram56 : Tree 12 := .close 8 0x72969286928595629271768372838632
private theorem box12112_25_gram56_checked : box12112_25_gram56.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram55_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram56_run (by decide +kernel)

private def box12112_25_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram55_right.bind (run row12112Orientation.signs 2 0x92866582))).map Grid.toRows)
private def box12112_25_gram57_run0 : Option (Grid 12) := box12112_25_gram57_run0Rows.map Grid.ofRows
private theorem box12112_25_gram57_run0_eq : (box12112_25_gram55_right.bind (run row12112Orientation.signs 2 0x92866582)) = box12112_25_gram57_run0 := by decide +kernel

private theorem box12112_25_gram57_run : box12112_25_gram55_right.bind (run row12112Orientation.signs 2 0x92866582) = box12112_25_gram57_run0 :=
  box12112_25_gram57_run0_eq

private def box12112_25_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram57_run0 0 0 2 3 (88315607313555) false).map Grid.toRows)
private def box12112_25_gram57_left : Option (Grid 12) := box12112_25_gram57_leftRows.map Grid.ofRows
private theorem box12112_25_gram57_left_eq : splitChild? row12112Orientation.signs box12112_25_gram57_run0 0 0 2 3 (88315607313555) false = box12112_25_gram57_left := by decide +kernel

private def box12112_25_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram57_run0 0 0 2 3 (88315607313555) true).map Grid.toRows)
private def box12112_25_gram57_right : Option (Grid 12) := box12112_25_gram57_rightRows.map Grid.ofRows
private theorem box12112_25_gram57_right_eq : splitChild? row12112Orientation.signs box12112_25_gram57_run0 0 0 2 3 (88315607313555) true = box12112_25_gram57_right := by decide +kernel

private def box12112_25_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram57_left.bind (run row12112Orientation.signs 18 0x928692769285768372839582956286326598829695629271728371839182653281322130))).map Grid.toRows)
private def box12112_25_gram58_run0 : Option (Grid 12) := box12112_25_gram58_run0Rows.map Grid.ofRows
private theorem box12112_25_gram58_run0_eq : (box12112_25_gram57_left.bind (run row12112Orientation.signs 18 0x928692769285768372839582956286326598829695629271728371839182653281322130)) = box12112_25_gram58_run0 := by decide +kernel

private theorem box12112_25_gram58_run : box12112_25_gram57_left.bind (run row12112Orientation.signs 18 0x928692769285768372839582956286326598829695629271728371839182653281322130) = box12112_25_gram58_run0 :=
  box12112_25_gram58_run0_eq

def box12112_25_gram58 : Tree 12 := .close 18 0x928692769285768372839582956286326598829695629271728371839182653281322130
private theorem box12112_25_gram58_checked : box12112_25_gram58.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram57_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram58_run (by decide +kernel)

private def box12112_25_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram57_right.bind (run row12112Orientation.signs 11 0x92869276928576837283726395628632653292712130))).map Grid.toRows)
private def box12112_25_gram59_run0 : Option (Grid 12) := box12112_25_gram59_run0Rows.map Grid.ofRows
private theorem box12112_25_gram59_run0_eq : (box12112_25_gram57_right.bind (run row12112Orientation.signs 11 0x92869276928576837283726395628632653292712130)) = box12112_25_gram59_run0 := by decide +kernel

private theorem box12112_25_gram59_run : box12112_25_gram57_right.bind (run row12112Orientation.signs 11 0x92869276928576837283726395628632653292712130) = box12112_25_gram59_run0 :=
  box12112_25_gram59_run0_eq

def box12112_25_gram59 : Tree 12 := .close 11 0x92869276928576837283726395628632653292712130
private theorem box12112_25_gram59_checked : box12112_25_gram59.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram57_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram59_run (by decide +kernel)

def box12112_25_gram57 : Tree 12 := .split 2 0x92866582 2 3 (88315607313555) box12112_25_gram58 box12112_25_gram59
private theorem box12112_25_gram57_checked : box12112_25_gram57.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram55_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram57_run box12112_25_gram57_left_eq box12112_25_gram57_right_eq box12112_25_gram58_checked box12112_25_gram59_checked

def box12112_25_gram55 : Tree 12 := .split 9 0x213072836532326086737263863260326320 2 8 (-91367277783123) box12112_25_gram56 box12112_25_gram57
private theorem box12112_25_gram55_checked : box12112_25_gram55.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram25_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram55_run box12112_25_gram55_left_eq box12112_25_gram55_right_eq box12112_25_gram56_checked box12112_25_gram57_checked

def box12112_25_gram25 : Tree 12 := .split 0 0x0 2 3 (69513313668360) box12112_25_gram26 box12112_25_gram55
private theorem box12112_25_gram25_checked : box12112_25_gram25.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram24_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram25_run box12112_25_gram25_left_eq box12112_25_gram25_right_eq box12112_25_gram26_checked box12112_25_gram55_checked

private def box12112_25_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram24_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_25_gram60_run0 : Option (Grid 12) := box12112_25_gram60_run0Rows.map Grid.ofRows
private theorem box12112_25_gram60_run0_eq : (box12112_25_gram24_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_25_gram60_run0 := by decide +kernel

private theorem box12112_25_gram60_run : box12112_25_gram24_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_25_gram60_run0 :=
  box12112_25_gram60_run0_eq

private def box12112_25_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram60_run0 0 0 2 3 (69513313668360) false).map Grid.toRows)
private def box12112_25_gram60_left : Option (Grid 12) := box12112_25_gram60_leftRows.map Grid.ofRows
private theorem box12112_25_gram60_left_eq : splitChild? row12112Orientation.signs box12112_25_gram60_run0 0 0 2 3 (69513313668360) false = box12112_25_gram60_left := by decide +kernel

private def box12112_25_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram60_run0 0 0 2 3 (69513313668360) true).map Grid.toRows)
private def box12112_25_gram60_right : Option (Grid 12) := box12112_25_gram60_rightRows.map Grid.ofRows
private theorem box12112_25_gram60_right_eq : splitChild? row12112Orientation.signs box12112_25_gram60_run0 0 0 2 3 (69513313668360) true = box12112_25_gram60_right := by decide +kernel

private theorem box12112_25_gram61_run : box12112_25_gram60_left.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram60_left :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram60_left

private def box12112_25_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram60_left 0 0 3 6 (-98381927949954) false).map Grid.toRows)
private def box12112_25_gram61_left : Option (Grid 12) := box12112_25_gram61_leftRows.map Grid.ofRows
private theorem box12112_25_gram61_left_eq : splitChild? row12112Orientation.signs box12112_25_gram60_left 0 0 3 6 (-98381927949954) false = box12112_25_gram61_left := by decide +kernel

private def box12112_25_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram60_left 0 0 3 6 (-98381927949954) true).map Grid.toRows)
private def box12112_25_gram61_right : Option (Grid 12) := box12112_25_gram61_rightRows.map Grid.ofRows
private theorem box12112_25_gram61_right_eq : splitChild? row12112Orientation.signs box12112_25_gram60_left 0 0 3 6 (-98381927949954) true = box12112_25_gram61_right := by decide +kernel

private theorem box12112_25_gram62_run : box12112_25_gram61_left.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram61_left :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram61_left

private def box12112_25_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram61_left 0 0 2 8 (-48545748828427) false).map Grid.toRows)
private def box12112_25_gram62_left : Option (Grid 12) := box12112_25_gram62_leftRows.map Grid.ofRows
private theorem box12112_25_gram62_left_eq : splitChild? row12112Orientation.signs box12112_25_gram61_left 0 0 2 8 (-48545748828427) false = box12112_25_gram62_left := by decide +kernel

private def box12112_25_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram61_left 0 0 2 8 (-48545748828427) true).map Grid.toRows)
private def box12112_25_gram62_right : Option (Grid 12) := box12112_25_gram62_rightRows.map Grid.ofRows
private theorem box12112_25_gram62_right_eq : splitChild? row12112Orientation.signs box12112_25_gram61_left 0 0 2 8 (-48545748828427) true = box12112_25_gram62_right := by decide +kernel

private theorem box12112_25_gram63_run : box12112_25_gram62_left.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram62_left :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram62_left

private def box12112_25_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram62_left 0 0 2 3 (48324149009719) false).map Grid.toRows)
private def box12112_25_gram63_left : Option (Grid 12) := box12112_25_gram63_leftRows.map Grid.ofRows
private theorem box12112_25_gram63_left_eq : splitChild? row12112Orientation.signs box12112_25_gram62_left 0 0 2 3 (48324149009719) false = box12112_25_gram63_left := by decide +kernel

private def box12112_25_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram62_left 0 0 2 3 (48324149009719) true).map Grid.toRows)
private def box12112_25_gram63_right : Option (Grid 12) := box12112_25_gram63_rightRows.map Grid.ofRows
private theorem box12112_25_gram63_right_eq : splitChild? row12112Orientation.signs box12112_25_gram62_left 0 0 2 3 (48324149009719) true = box12112_25_gram63_right := by decide +kernel

private def box12112_25_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram63_left.bind (run row12112Orientation.signs 18 0x843184214321218042989283813281709375807395827562703292877683728365322130))).map Grid.toRows)
private def box12112_25_gram64_run0 : Option (Grid 12) := box12112_25_gram64_run0Rows.map Grid.ofRows
private theorem box12112_25_gram64_run0_eq : (box12112_25_gram63_left.bind (run row12112Orientation.signs 18 0x843184214321218042989283813281709375807395827562703292877683728365322130)) = box12112_25_gram64_run0 := by decide +kernel

private theorem box12112_25_gram64_run : box12112_25_gram63_left.bind (run row12112Orientation.signs 18 0x843184214321218042989283813281709375807395827562703292877683728365322130) = box12112_25_gram64_run0 :=
  box12112_25_gram64_run0_eq

def box12112_25_gram64 : Tree 12 := .close 18 0x843184214321218042989283813281709375807395827562703292877683728365322130
private theorem box12112_25_gram64_checked : box12112_25_gram64.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram63_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram64_run (by decide +kernel)

private def box12112_25_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram63_right.bind (run row12112Orientation.signs 6 0x843184214321421081322130))).map Grid.toRows)
private def box12112_25_gram65_run0 : Option (Grid 12) := box12112_25_gram65_run0Rows.map Grid.ofRows
private theorem box12112_25_gram65_run0_eq : (box12112_25_gram63_right.bind (run row12112Orientation.signs 6 0x843184214321421081322130)) = box12112_25_gram65_run0 := by decide +kernel

private theorem box12112_25_gram65_run : box12112_25_gram63_right.bind (run row12112Orientation.signs 6 0x843184214321421081322130) = box12112_25_gram65_run0 :=
  box12112_25_gram65_run0_eq

def box12112_25_gram65 : Tree 12 := .close 6 0x843184214321421081322130
private theorem box12112_25_gram65_checked : box12112_25_gram65.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram63_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram65_run (by decide +kernel)

def box12112_25_gram63 : Tree 12 := .split 0 0x0 2 3 (48324149009719) box12112_25_gram64 box12112_25_gram65
private theorem box12112_25_gram63_checked : box12112_25_gram63.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram62_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram63_run box12112_25_gram63_left_eq box12112_25_gram63_right_eq box12112_25_gram64_checked box12112_25_gram65_checked

private def box12112_25_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram62_right.bind (run row12112Orientation.signs 3 0x937575827283))).map Grid.toRows)
private def box12112_25_gram66_run0 : Option (Grid 12) := box12112_25_gram66_run0Rows.map Grid.ofRows
private theorem box12112_25_gram66_run0_eq : (box12112_25_gram62_right.bind (run row12112Orientation.signs 3 0x937575827283)) = box12112_25_gram66_run0 := by decide +kernel

private theorem box12112_25_gram66_run : box12112_25_gram62_right.bind (run row12112Orientation.signs 3 0x937575827283) = box12112_25_gram66_run0 :=
  box12112_25_gram66_run0_eq

private def box12112_25_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram66_run0 0 0 2 3 (48324149009719) false).map Grid.toRows)
private def box12112_25_gram66_left : Option (Grid 12) := box12112_25_gram66_leftRows.map Grid.ofRows
private theorem box12112_25_gram66_left_eq : splitChild? row12112Orientation.signs box12112_25_gram66_run0 0 0 2 3 (48324149009719) false = box12112_25_gram66_left := by decide +kernel

private def box12112_25_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram66_run0 0 0 2 3 (48324149009719) true).map Grid.toRows)
private def box12112_25_gram66_right : Option (Grid 12) := box12112_25_gram66_rightRows.map Grid.ofRows
private theorem box12112_25_gram66_right_eq : splitChild? row12112Orientation.signs box12112_25_gram66_run0 0 0 2 3 (48324149009719) true = box12112_25_gram66_right := by decide +kernel

private def box12112_25_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram66_left.bind (run row12112Orientation.signs 7 0x8431432121804298928381322130))).map Grid.toRows)
private def box12112_25_gram67_run0 : Option (Grid 12) := box12112_25_gram67_run0Rows.map Grid.ofRows
private theorem box12112_25_gram67_run0_eq : (box12112_25_gram66_left.bind (run row12112Orientation.signs 7 0x8431432121804298928381322130)) = box12112_25_gram67_run0 := by decide +kernel

private theorem box12112_25_gram67_run : box12112_25_gram66_left.bind (run row12112Orientation.signs 7 0x8431432121804298928381322130) = box12112_25_gram67_run0 :=
  box12112_25_gram67_run0_eq

def box12112_25_gram67 : Tree 12 := .close 7 0x8431432121804298928381322130
private theorem box12112_25_gram67_checked : box12112_25_gram67.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram66_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram67_run (by decide +kernel)

private def box12112_25_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram66_right.bind (run row12112Orientation.signs 6 0x843184214321421081322130))).map Grid.toRows)
private def box12112_25_gram68_run0 : Option (Grid 12) := box12112_25_gram68_run0Rows.map Grid.ofRows
private theorem box12112_25_gram68_run0_eq : (box12112_25_gram66_right.bind (run row12112Orientation.signs 6 0x843184214321421081322130)) = box12112_25_gram68_run0 := by decide +kernel

private theorem box12112_25_gram68_run : box12112_25_gram66_right.bind (run row12112Orientation.signs 6 0x843184214321421081322130) = box12112_25_gram68_run0 :=
  box12112_25_gram68_run0_eq

def box12112_25_gram68 : Tree 12 := .close 6 0x843184214321421081322130
private theorem box12112_25_gram68_checked : box12112_25_gram68.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram66_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram68_run (by decide +kernel)

def box12112_25_gram66 : Tree 12 := .split 3 0x937575827283 2 3 (48324149009719) box12112_25_gram67 box12112_25_gram68
private theorem box12112_25_gram66_checked : box12112_25_gram66.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram62_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram66_run box12112_25_gram66_left_eq box12112_25_gram66_right_eq box12112_25_gram67_checked box12112_25_gram68_checked

def box12112_25_gram62 : Tree 12 := .split 0 0x0 2 8 (-48545748828427) box12112_25_gram63 box12112_25_gram66
private theorem box12112_25_gram62_checked : box12112_25_gram62.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram61_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram62_run box12112_25_gram62_left_eq box12112_25_gram62_right_eq box12112_25_gram63_checked box12112_25_gram66_checked

private def box12112_25_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram61_right.bind (run row12112Orientation.signs 2 0x65326130))).map Grid.toRows)
private def box12112_25_gram69_run0 : Option (Grid 12) := box12112_25_gram69_run0Rows.map Grid.ofRows
private theorem box12112_25_gram69_run0_eq : (box12112_25_gram61_right.bind (run row12112Orientation.signs 2 0x65326130)) = box12112_25_gram69_run0 := by decide +kernel

private theorem box12112_25_gram69_run : box12112_25_gram61_right.bind (run row12112Orientation.signs 2 0x65326130) = box12112_25_gram69_run0 :=
  box12112_25_gram69_run0_eq

private def box12112_25_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram69_run0 0 0 2 8 (-48545748828427) false).map Grid.toRows)
private def box12112_25_gram69_left : Option (Grid 12) := box12112_25_gram69_leftRows.map Grid.ofRows
private theorem box12112_25_gram69_left_eq : splitChild? row12112Orientation.signs box12112_25_gram69_run0 0 0 2 8 (-48545748828427) false = box12112_25_gram69_left := by decide +kernel

private def box12112_25_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram69_run0 0 0 2 8 (-48545748828427) true).map Grid.toRows)
private def box12112_25_gram69_right : Option (Grid 12) := box12112_25_gram69_rightRows.map Grid.ofRows
private theorem box12112_25_gram69_right_eq : splitChild? row12112Orientation.signs box12112_25_gram69_run0 0 0 2 8 (-48545748828427) true = box12112_25_gram69_right := by decide +kernel

private def box12112_25_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram69_left.bind (run row12112Orientation.signs 1 0x8652))).map Grid.toRows)
private def box12112_25_gram70_run0 : Option (Grid 12) := box12112_25_gram70_run0Rows.map Grid.ofRows
private theorem box12112_25_gram70_run0_eq : (box12112_25_gram69_left.bind (run row12112Orientation.signs 1 0x8652)) = box12112_25_gram70_run0 := by decide +kernel

private theorem box12112_25_gram70_run : box12112_25_gram69_left.bind (run row12112Orientation.signs 1 0x8652) = box12112_25_gram70_run0 :=
  box12112_25_gram70_run0_eq

private def box12112_25_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram70_run0 0 0 2 3 (48324149009719) false).map Grid.toRows)
private def box12112_25_gram70_left : Option (Grid 12) := box12112_25_gram70_leftRows.map Grid.ofRows
private theorem box12112_25_gram70_left_eq : splitChild? row12112Orientation.signs box12112_25_gram70_run0 0 0 2 3 (48324149009719) false = box12112_25_gram70_left := by decide +kernel

private def box12112_25_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram70_run0 0 0 2 3 (48324149009719) true).map Grid.toRows)
private def box12112_25_gram70_right : Option (Grid 12) := box12112_25_gram70_rightRows.map Grid.ofRows
private theorem box12112_25_gram70_right_eq : splitChild? row12112Orientation.signs box12112_25_gram70_run0 0 0 2 3 (48324149009719) true = box12112_25_gram70_right := by decide +kernel

private def box12112_25_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram70_left.bind (run row12112Orientation.signs 12 0x843184214321218042989283813293868163863261322130))).map Grid.toRows)
private def box12112_25_gram71_run0 : Option (Grid 12) := box12112_25_gram71_run0Rows.map Grid.ofRows
private theorem box12112_25_gram71_run0_eq : (box12112_25_gram70_left.bind (run row12112Orientation.signs 12 0x843184214321218042989283813293868163863261322130)) = box12112_25_gram71_run0 := by decide +kernel

private theorem box12112_25_gram71_run : box12112_25_gram70_left.bind (run row12112Orientation.signs 12 0x843184214321218042989283813293868163863261322130) = box12112_25_gram71_run0 :=
  box12112_25_gram71_run0_eq

def box12112_25_gram71 : Tree 12 := .close 12 0x843184214321218042989283813293868163863261322130
private theorem box12112_25_gram71_checked : box12112_25_gram71.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram70_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram71_run (by decide +kernel)

private def box12112_25_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram70_right.bind (run row12112Orientation.signs 6 0x843184214321421081322130))).map Grid.toRows)
private def box12112_25_gram72_run0 : Option (Grid 12) := box12112_25_gram72_run0Rows.map Grid.ofRows
private theorem box12112_25_gram72_run0_eq : (box12112_25_gram70_right.bind (run row12112Orientation.signs 6 0x843184214321421081322130)) = box12112_25_gram72_run0 := by decide +kernel

private theorem box12112_25_gram72_run : box12112_25_gram70_right.bind (run row12112Orientation.signs 6 0x843184214321421081322130) = box12112_25_gram72_run0 :=
  box12112_25_gram72_run0_eq

def box12112_25_gram72 : Tree 12 := .close 6 0x843184214321421081322130
private theorem box12112_25_gram72_checked : box12112_25_gram72.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram70_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram72_run (by decide +kernel)

def box12112_25_gram70 : Tree 12 := .split 1 0x8652 2 3 (48324149009719) box12112_25_gram71 box12112_25_gram72
private theorem box12112_25_gram70_checked : box12112_25_gram70.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram69_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram70_run box12112_25_gram70_left_eq box12112_25_gram70_right_eq box12112_25_gram71_checked box12112_25_gram72_checked

private def box12112_25_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram69_right.bind (run row12112Orientation.signs 25 0x8241843143212180816342988193928391839382936292836130928693759582608275628632428576837283658253828652))).map Grid.toRows)
private def box12112_25_gram73_run0 : Option (Grid 12) := box12112_25_gram73_run0Rows.map Grid.ofRows
private theorem box12112_25_gram73_run0_eq : (box12112_25_gram69_right.bind (run row12112Orientation.signs 25 0x8241843143212180816342988193928391839382936292836130928693759582608275628632428576837283658253828652)) = box12112_25_gram73_run0 := by decide +kernel

private theorem box12112_25_gram73_run : box12112_25_gram69_right.bind (run row12112Orientation.signs 25 0x8241843143212180816342988193928391839382936292836130928693759582608275628632428576837283658253828652) = box12112_25_gram73_run0 :=
  box12112_25_gram73_run0_eq

def box12112_25_gram73 : Tree 12 := .close 25 0x8241843143212180816342988193928391839382936292836130928693759582608275628632428576837283658253828652
private theorem box12112_25_gram73_checked : box12112_25_gram73.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram69_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram73_run (by decide +kernel)

def box12112_25_gram69 : Tree 12 := .split 2 0x65326130 2 8 (-48545748828427) box12112_25_gram70 box12112_25_gram73
private theorem box12112_25_gram69_checked : box12112_25_gram69.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram61_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram69_run box12112_25_gram69_left_eq box12112_25_gram69_right_eq box12112_25_gram70_checked box12112_25_gram73_checked

def box12112_25_gram61 : Tree 12 := .split 0 0x0 3 6 (-98381927949954) box12112_25_gram62 box12112_25_gram69
private theorem box12112_25_gram61_checked : box12112_25_gram61.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram60_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram61_run box12112_25_gram61_left_eq box12112_25_gram61_right_eq box12112_25_gram62_checked box12112_25_gram69_checked

private def box12112_25_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram60_right.bind (run row12112Orientation.signs 4 0x4210213032606032))).map Grid.toRows)
private def box12112_25_gram74_run0 : Option (Grid 12) := box12112_25_gram74_run0Rows.map Grid.ofRows
private theorem box12112_25_gram74_run0_eq : (box12112_25_gram60_right.bind (run row12112Orientation.signs 4 0x4210213032606032)) = box12112_25_gram74_run0 := by decide +kernel

private theorem box12112_25_gram74_run : box12112_25_gram60_right.bind (run row12112Orientation.signs 4 0x4210213032606032) = box12112_25_gram74_run0 :=
  box12112_25_gram74_run0_eq

private def box12112_25_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram74_run0 0 0 2 8 (-48545748828427) false).map Grid.toRows)
private def box12112_25_gram74_left : Option (Grid 12) := box12112_25_gram74_leftRows.map Grid.ofRows
private theorem box12112_25_gram74_left_eq : splitChild? row12112Orientation.signs box12112_25_gram74_run0 0 0 2 8 (-48545748828427) false = box12112_25_gram74_left := by decide +kernel

private def box12112_25_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram74_run0 0 0 2 8 (-48545748828427) true).map Grid.toRows)
private def box12112_25_gram74_right : Option (Grid 12) := box12112_25_gram74_rightRows.map Grid.ofRows
private theorem box12112_25_gram74_right_eq : splitChild? row12112Orientation.signs box12112_25_gram74_run0 0 0 2 8 (-48545748828427) true = box12112_25_gram74_right := by decide +kernel

private theorem box12112_25_gram75_run : box12112_25_gram74_left.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram74_left :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram74_left

private def box12112_25_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram74_left 0 0 2 3 (88315607313555) false).map Grid.toRows)
private def box12112_25_gram75_left : Option (Grid 12) := box12112_25_gram75_leftRows.map Grid.ofRows
private theorem box12112_25_gram75_left_eq : splitChild? row12112Orientation.signs box12112_25_gram74_left 0 0 2 3 (88315607313555) false = box12112_25_gram75_left := by decide +kernel

private def box12112_25_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram74_left 0 0 2 3 (88315607313555) true).map Grid.toRows)
private def box12112_25_gram75_right : Option (Grid 12) := box12112_25_gram75_rightRows.map Grid.ofRows
private theorem box12112_25_gram75_right_eq : splitChild? row12112Orientation.signs box12112_25_gram74_left 0 0 2 3 (88315607313555) true = box12112_25_gram75_right := by decide +kernel

private def box12112_25_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram75_left.bind (run row12112Orientation.signs 11 0x84214280423042108453538281328032403143212130))).map Grid.toRows)
private def box12112_25_gram76_run0 : Option (Grid 12) := box12112_25_gram76_run0Rows.map Grid.ofRows
private theorem box12112_25_gram76_run0_eq : (box12112_25_gram75_left.bind (run row12112Orientation.signs 11 0x84214280423042108453538281328032403143212130)) = box12112_25_gram76_run0 := by decide +kernel

private theorem box12112_25_gram76_run : box12112_25_gram75_left.bind (run row12112Orientation.signs 11 0x84214280423042108453538281328032403143212130) = box12112_25_gram76_run0 :=
  box12112_25_gram76_run0_eq

def box12112_25_gram76 : Tree 12 := .close 11 0x84214280423042108453538281328032403143212130
private theorem box12112_25_gram76_checked : box12112_25_gram76.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram75_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram76_run (by decide +kernel)

private def box12112_25_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram75_right.bind (run row12112Orientation.signs 11 0x84318421432132602130421032108132603221306320))).map Grid.toRows)
private def box12112_25_gram77_run0 : Option (Grid 12) := box12112_25_gram77_run0Rows.map Grid.ofRows
private theorem box12112_25_gram77_run0_eq : (box12112_25_gram75_right.bind (run row12112Orientation.signs 11 0x84318421432132602130421032108132603221306320)) = box12112_25_gram77_run0 := by decide +kernel

private theorem box12112_25_gram77_run : box12112_25_gram75_right.bind (run row12112Orientation.signs 11 0x84318421432132602130421032108132603221306320) = box12112_25_gram77_run0 :=
  box12112_25_gram77_run0_eq

def box12112_25_gram77 : Tree 12 := .close 11 0x84318421432132602130421032108132603221306320
private theorem box12112_25_gram77_checked : box12112_25_gram77.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram75_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram77_run (by decide +kernel)

def box12112_25_gram75 : Tree 12 := .split 0 0x0 2 3 (88315607313555) box12112_25_gram76 box12112_25_gram77
private theorem box12112_25_gram75_checked : box12112_25_gram75.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram74_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram75_run box12112_25_gram75_left_eq box12112_25_gram75_right_eq box12112_25_gram76_checked box12112_25_gram77_checked

private def box12112_25_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram74_right.bind (run row12112Orientation.signs 8 0x80418431403184214321402142858132))).map Grid.toRows)
private def box12112_25_gram78_run0 : Option (Grid 12) := box12112_25_gram78_run0Rows.map Grid.ofRows
private theorem box12112_25_gram78_run0_eq : (box12112_25_gram74_right.bind (run row12112Orientation.signs 8 0x80418431403184214321402142858132)) = box12112_25_gram78_run0 := by decide +kernel

private theorem box12112_25_gram78_run : box12112_25_gram74_right.bind (run row12112Orientation.signs 8 0x80418431403184214321402142858132) = box12112_25_gram78_run0 :=
  box12112_25_gram78_run0_eq

def box12112_25_gram78 : Tree 12 := .close 8 0x80418431403184214321402142858132
private theorem box12112_25_gram78_checked : box12112_25_gram78.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram74_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram78_run (by decide +kernel)

def box12112_25_gram74 : Tree 12 := .split 4 0x4210213032606032 2 8 (-48545748828427) box12112_25_gram75 box12112_25_gram78
private theorem box12112_25_gram74_checked : box12112_25_gram74.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram60_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram74_run box12112_25_gram74_left_eq box12112_25_gram74_right_eq box12112_25_gram75_checked box12112_25_gram78_checked

def box12112_25_gram60 : Tree 12 := .split 1 0x4285 2 3 (69513313668360) box12112_25_gram61 box12112_25_gram74
private theorem box12112_25_gram60_checked : box12112_25_gram60.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram24_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram60_run box12112_25_gram60_left_eq box12112_25_gram60_right_eq box12112_25_gram61_checked box12112_25_gram74_checked

def box12112_25_gram24 : Tree 12 := .split 1 0x7263 2 8 (-69956513305775) box12112_25_gram25 box12112_25_gram60
private theorem box12112_25_gram24_checked : box12112_25_gram24.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram20_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram24_run box12112_25_gram24_left_eq box12112_25_gram24_right_eq box12112_25_gram25_checked box12112_25_gram60_checked

def box12112_25_gram20 : Tree 12 := .split 0 0x0 3 6 (-121995195479076) box12112_25_gram21 box12112_25_gram24
private theorem box12112_25_gram20_checked : box12112_25_gram20.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram2_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram20_run box12112_25_gram20_left_eq box12112_25_gram20_right_eq box12112_25_gram21_checked box12112_25_gram24_checked

def box12112_25_gram2 : Tree 12 := .split 2 0x32606032 2 8 (-112778042260471) box12112_25_gram3 box12112_25_gram20
theorem box12112_25_gram2_checked : box12112_25_gram2.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram1_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram2_run box12112_25_gram2_left_eq box12112_25_gram2_right_eq box12112_25_gram3_checked box12112_25_gram20_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
