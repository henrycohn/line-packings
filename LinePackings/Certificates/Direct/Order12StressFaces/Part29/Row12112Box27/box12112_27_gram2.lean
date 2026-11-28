module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box27.Bounds

/-! # Gram checks for row 12112 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_27_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram1_left.bind (run row12112Orientation.signs 3 0x326060323260))).map Grid.toRows)
private def box12112_27_gram2_run0 : Option (Grid 12) := box12112_27_gram2_run0Rows.map Grid.ofRows
private theorem box12112_27_gram2_run0_eq : (box12112_27_gram1_left.bind (run row12112Orientation.signs 3 0x326060323260)) = box12112_27_gram2_run0 := by decide +kernel

private theorem box12112_27_gram2_run : box12112_27_gram1_left.bind (run row12112Orientation.signs 3 0x326060323260) = box12112_27_gram2_run0 :=
  box12112_27_gram2_run0_eq

private def box12112_27_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram2_run0 0 0 2 8 (-112255124427073) false).map Grid.toRows)
private def box12112_27_gram2_left : Option (Grid 12) := box12112_27_gram2_leftRows.map Grid.ofRows
private theorem box12112_27_gram2_left_eq : splitChild? row12112Orientation.signs box12112_27_gram2_run0 0 0 2 8 (-112255124427073) false = box12112_27_gram2_left := by decide +kernel

private def box12112_27_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram2_run0 0 0 2 8 (-112255124427073) true).map Grid.toRows)
private def box12112_27_gram2_right : Option (Grid 12) := box12112_27_gram2_rightRows.map Grid.ofRows
private theorem box12112_27_gram2_right_eq : splitChild? row12112Orientation.signs box12112_27_gram2_run0 0 0 2 8 (-112255124427073) true = box12112_27_gram2_right := by decide +kernel

private def box12112_27_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram2_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_27_gram3_run0 : Option (Grid 12) := box12112_27_gram3_run0Rows.map Grid.ofRows
private theorem box12112_27_gram3_run0_eq : (box12112_27_gram2_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_27_gram3_run0 := by decide +kernel

private theorem box12112_27_gram3_run : box12112_27_gram2_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_27_gram3_run0 :=
  box12112_27_gram3_run0_eq

private def box12112_27_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram3_run0 0 0 3 6 (-120791032827466) false).map Grid.toRows)
private def box12112_27_gram3_left : Option (Grid 12) := box12112_27_gram3_leftRows.map Grid.ofRows
private theorem box12112_27_gram3_left_eq : splitChild? row12112Orientation.signs box12112_27_gram3_run0 0 0 3 6 (-120791032827466) false = box12112_27_gram3_left := by decide +kernel

private def box12112_27_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram3_run0 0 0 3 6 (-120791032827466) true).map Grid.toRows)
private def box12112_27_gram3_right : Option (Grid 12) := box12112_27_gram3_rightRows.map Grid.ofRows
private theorem box12112_27_gram3_right_eq : splitChild? row12112Orientation.signs box12112_27_gram3_run0 0 0 3 6 (-120791032827466) true = box12112_27_gram3_right := by decide +kernel

private def box12112_27_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram3_left.bind (run row12112Orientation.signs 9 0x976276327298928792868673827372638632))).map Grid.toRows)
private def box12112_27_gram4_run0 : Option (Grid 12) := box12112_27_gram4_run0Rows.map Grid.ofRows
private theorem box12112_27_gram4_run0_eq : (box12112_27_gram3_left.bind (run row12112Orientation.signs 9 0x976276327298928792868673827372638632)) = box12112_27_gram4_run0 := by decide +kernel

private theorem box12112_27_gram4_run : box12112_27_gram3_left.bind (run row12112Orientation.signs 9 0x976276327298928792868673827372638632) = box12112_27_gram4_run0 :=
  box12112_27_gram4_run0_eq

def box12112_27_gram4 : Tree 12 := .close 9 0x976276327298928792868673827372638632
private theorem box12112_27_gram4_checked : box12112_27_gram4.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram3_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram4_run (by decide +kernel)

private def box12112_27_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram3_right.bind (run row12112Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12112_27_gram5_run0 : Option (Grid 12) := box12112_27_gram5_run0Rows.map Grid.ofRows
private theorem box12112_27_gram5_run0_eq : (box12112_27_gram3_right.bind (run row12112Orientation.signs 1 0x7263)) = box12112_27_gram5_run0 := by decide +kernel

private theorem box12112_27_gram5_run : box12112_27_gram3_right.bind (run row12112Orientation.signs 1 0x7263) = box12112_27_gram5_run0 :=
  box12112_27_gram5_run0_eq

private def box12112_27_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram5_run0 0 0 2 3 (70426022367554) false).map Grid.toRows)
private def box12112_27_gram5_left : Option (Grid 12) := box12112_27_gram5_leftRows.map Grid.ofRows
private theorem box12112_27_gram5_left_eq : splitChild? row12112Orientation.signs box12112_27_gram5_run0 0 0 2 3 (70426022367554) false = box12112_27_gram5_left := by decide +kernel

private def box12112_27_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram5_run0 0 0 2 3 (70426022367554) true).map Grid.toRows)
private def box12112_27_gram5_right : Option (Grid 12) := box12112_27_gram5_rightRows.map Grid.ofRows
private theorem box12112_27_gram5_right_eq : splitChild? row12112Orientation.signs box12112_27_gram5_run0 0 0 2 3 (70426022367554) true = box12112_27_gram5_right := by decide +kernel

private def box12112_27_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram5_left.bind (run row12112Orientation.signs 2 0x72832130))).map Grid.toRows)
private def box12112_27_gram6_run0 : Option (Grid 12) := box12112_27_gram6_run0Rows.map Grid.ofRows
private theorem box12112_27_gram6_run0_eq : (box12112_27_gram5_left.bind (run row12112Orientation.signs 2 0x72832130)) = box12112_27_gram6_run0 := by decide +kernel

private theorem box12112_27_gram6_run : box12112_27_gram5_left.bind (run row12112Orientation.signs 2 0x72832130) = box12112_27_gram6_run0 :=
  box12112_27_gram6_run0_eq

private def box12112_27_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram6_run0 0 0 2 8 (-145470156004025) false).map Grid.toRows)
private def box12112_27_gram6_left : Option (Grid 12) := box12112_27_gram6_leftRows.map Grid.ofRows
private theorem box12112_27_gram6_left_eq : splitChild? row12112Orientation.signs box12112_27_gram6_run0 0 0 2 8 (-145470156004025) false = box12112_27_gram6_left := by decide +kernel

private def box12112_27_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram6_run0 0 0 2 8 (-145470156004025) true).map Grid.toRows)
private def box12112_27_gram6_right : Option (Grid 12) := box12112_27_gram6_rightRows.map Grid.ofRows
private theorem box12112_27_gram6_right_eq : splitChild? row12112Orientation.signs box12112_27_gram6_run0 0 0 2 8 (-145470156004025) true = box12112_27_gram6_right := by decide +kernel

private def box12112_27_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram6_left.bind (run row12112Orientation.signs 23 0x91639362613292716130213032106398619721979276867372639372637291726172763272989276768372838632))).map Grid.toRows)
private def box12112_27_gram7_run0 : Option (Grid 12) := box12112_27_gram7_run0Rows.map Grid.ofRows
private theorem box12112_27_gram7_run0_eq : (box12112_27_gram6_left.bind (run row12112Orientation.signs 23 0x91639362613292716130213032106398619721979276867372639372637291726172763272989276768372838632)) = box12112_27_gram7_run0 := by decide +kernel

private theorem box12112_27_gram7_run : box12112_27_gram6_left.bind (run row12112Orientation.signs 23 0x91639362613292716130213032106398619721979276867372639372637291726172763272989276768372838632) = box12112_27_gram7_run0 :=
  box12112_27_gram7_run0_eq

def box12112_27_gram7 : Tree 12 := .close 23 0x91639362613292716130213032106398619721979276867372639372637291726172763272989276768372838632
private theorem box12112_27_gram7_checked : box12112_27_gram7.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram6_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram7_run (by decide +kernel)

private theorem box12112_27_gram8_run : box12112_27_gram6_right.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram6_right :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram6_right

private def box12112_27_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram6_right 0 0 3 6 (-97237388637249) false).map Grid.toRows)
private def box12112_27_gram8_left : Option (Grid 12) := box12112_27_gram8_leftRows.map Grid.ofRows
private theorem box12112_27_gram8_left_eq : splitChild? row12112Orientation.signs box12112_27_gram6_right 0 0 3 6 (-97237388637249) false = box12112_27_gram8_left := by decide +kernel

private def box12112_27_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram6_right 0 0 3 6 (-97237388637249) true).map Grid.toRows)
private def box12112_27_gram8_right : Option (Grid 12) := box12112_27_gram8_rightRows.map Grid.ofRows
private theorem box12112_27_gram8_right_eq : splitChild? row12112Orientation.signs box12112_27_gram6_right 0 0 3 6 (-97237388637249) true = box12112_27_gram8_right := by decide +kernel

private def box12112_27_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram8_left.bind (run row12112Orientation.signs 9 0x639893659582658293729286867386326532))).map Grid.toRows)
private def box12112_27_gram9_run0 : Option (Grid 12) := box12112_27_gram9_run0Rows.map Grid.ofRows
private theorem box12112_27_gram9_run0_eq : (box12112_27_gram8_left.bind (run row12112Orientation.signs 9 0x639893659582658293729286867386326532)) = box12112_27_gram9_run0 := by decide +kernel

private theorem box12112_27_gram9_run : box12112_27_gram8_left.bind (run row12112Orientation.signs 9 0x639893659582658293729286867386326532) = box12112_27_gram9_run0 :=
  box12112_27_gram9_run0_eq

def box12112_27_gram9 : Tree 12 := .close 9 0x639893659582658293729286867386326532
private theorem box12112_27_gram9_checked : box12112_27_gram9.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram8_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram9_run (by decide +kernel)

private def box12112_27_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram8_right.bind (run row12112Orientation.signs 1 0x8673))).map Grid.toRows)
private def box12112_27_gram10_run0 : Option (Grid 12) := box12112_27_gram10_run0Rows.map Grid.ofRows
private theorem box12112_27_gram10_run0_eq : (box12112_27_gram8_right.bind (run row12112Orientation.signs 1 0x8673)) = box12112_27_gram10_run0 := by decide +kernel

private theorem box12112_27_gram10_run : box12112_27_gram8_right.bind (run row12112Orientation.signs 1 0x8673) = box12112_27_gram10_run0 :=
  box12112_27_gram10_run0_eq

private def box12112_27_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram10_run0 0 0 2 3 (49328053552879) false).map Grid.toRows)
private def box12112_27_gram10_left : Option (Grid 12) := box12112_27_gram10_leftRows.map Grid.ofRows
private theorem box12112_27_gram10_left_eq : splitChild? row12112Orientation.signs box12112_27_gram10_run0 0 0 2 3 (49328053552879) false = box12112_27_gram10_left := by decide +kernel

private def box12112_27_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram10_run0 0 0 2 3 (49328053552879) true).map Grid.toRows)
private def box12112_27_gram10_right : Option (Grid 12) := box12112_27_gram10_rightRows.map Grid.ofRows
private theorem box12112_27_gram10_right_eq : splitChild? row12112Orientation.signs box12112_27_gram10_run0 0 0 2 3 (49328053552879) true = box12112_27_gram10_right := by decide +kernel

private def box12112_27_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram10_left.bind (run row12112Orientation.signs 4 0x9271728365322130))).map Grid.toRows)
private def box12112_27_gram11_run0 : Option (Grid 12) := box12112_27_gram11_run0Rows.map Grid.ofRows
private theorem box12112_27_gram11_run0_eq : (box12112_27_gram10_left.bind (run row12112Orientation.signs 4 0x9271728365322130)) = box12112_27_gram11_run0 := by decide +kernel

private theorem box12112_27_gram11_run : box12112_27_gram10_left.bind (run row12112Orientation.signs 4 0x9271728365322130) = box12112_27_gram11_run0 :=
  box12112_27_gram11_run0_eq

private def box12112_27_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram11_run0 0 0 2 8 (-128862640215549) false).map Grid.toRows)
private def box12112_27_gram11_left : Option (Grid 12) := box12112_27_gram11_leftRows.map Grid.ofRows
private theorem box12112_27_gram11_left_eq : splitChild? row12112Orientation.signs box12112_27_gram11_run0 0 0 2 8 (-128862640215549) false = box12112_27_gram11_left := by decide +kernel

private def box12112_27_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram11_run0 0 0 2 8 (-128862640215549) true).map Grid.toRows)
private def box12112_27_gram11_right : Option (Grid 12) := box12112_27_gram11_rightRows.map Grid.ofRows
private theorem box12112_27_gram11_right_eq : splitChild? row12112Orientation.signs box12112_27_gram11_run0 0 0 2 8 (-128862640215549) true = box12112_27_gram11_right := by decide +kernel

private def box12112_27_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram11_left.bind (run row12112Orientation.signs 16 0x6395659365838673956363985396936595829271729892769286768365828632))).map Grid.toRows)
private def box12112_27_gram12_run0 : Option (Grid 12) := box12112_27_gram12_run0Rows.map Grid.ofRows
private theorem box12112_27_gram12_run0_eq : (box12112_27_gram11_left.bind (run row12112Orientation.signs 16 0x6395659365838673956363985396936595829271729892769286768365828632)) = box12112_27_gram12_run0 := by decide +kernel

private theorem box12112_27_gram12_run : box12112_27_gram11_left.bind (run row12112Orientation.signs 16 0x6395659365838673956363985396936595829271729892769286768365828632) = box12112_27_gram12_run0 :=
  box12112_27_gram12_run0_eq

def box12112_27_gram12 : Tree 12 := .close 16 0x6395659365838673956363985396936595829271729892769286768365828632
private theorem box12112_27_gram12_checked : box12112_27_gram12.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram11_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram12_run (by decide +kernel)

private def box12112_27_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram11_right.bind (run row12112Orientation.signs 6 0x958293729362928672838632))).map Grid.toRows)
private def box12112_27_gram13_run0 : Option (Grid 12) := box12112_27_gram13_run0Rows.map Grid.ofRows
private theorem box12112_27_gram13_run0_eq : (box12112_27_gram11_right.bind (run row12112Orientation.signs 6 0x958293729362928672838632)) = box12112_27_gram13_run0 := by decide +kernel

private theorem box12112_27_gram13_run : box12112_27_gram11_right.bind (run row12112Orientation.signs 6 0x958293729362928672838632) = box12112_27_gram13_run0 :=
  box12112_27_gram13_run0_eq

private def box12112_27_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram13_run0 0 0 3 6 (-85460566542141) false).map Grid.toRows)
private def box12112_27_gram13_left : Option (Grid 12) := box12112_27_gram13_leftRows.map Grid.ofRows
private theorem box12112_27_gram13_left_eq : splitChild? row12112Orientation.signs box12112_27_gram13_run0 0 0 3 6 (-85460566542141) false = box12112_27_gram13_left := by decide +kernel

private def box12112_27_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram13_run0 0 0 3 6 (-85460566542141) true).map Grid.toRows)
private def box12112_27_gram13_right : Option (Grid 12) := box12112_27_gram13_rightRows.map Grid.ofRows
private theorem box12112_27_gram13_right_eq : splitChild? row12112Orientation.signs box12112_27_gram13_run0 0 0 3 6 (-85460566542141) true = box12112_27_gram13_right := by decide +kernel

private def box12112_27_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram13_left.bind (run row12112Orientation.signs 6 0x639886326398936586326532))).map Grid.toRows)
private def box12112_27_gram14_run0 : Option (Grid 12) := box12112_27_gram14_run0Rows.map Grid.ofRows
private theorem box12112_27_gram14_run0_eq : (box12112_27_gram13_left.bind (run row12112Orientation.signs 6 0x639886326398936586326532)) = box12112_27_gram14_run0 := by decide +kernel

private theorem box12112_27_gram14_run : box12112_27_gram13_left.bind (run row12112Orientation.signs 6 0x639886326398936586326532) = box12112_27_gram14_run0 :=
  box12112_27_gram14_run0_eq

def box12112_27_gram14 : Tree 12 := .close 6 0x639886326398936586326532
private theorem box12112_27_gram14_checked : box12112_27_gram14.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram13_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram14_run (by decide +kernel)

private def box12112_27_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram13_right.bind (run row12112Orientation.signs 2 0x92868632))).map Grid.toRows)
private def box12112_27_gram15_run0 : Option (Grid 12) := box12112_27_gram15_run0Rows.map Grid.ofRows
private theorem box12112_27_gram15_run0_eq : (box12112_27_gram13_right.bind (run row12112Orientation.signs 2 0x92868632)) = box12112_27_gram15_run0 := by decide +kernel

private theorem box12112_27_gram15_run : box12112_27_gram13_right.bind (run row12112Orientation.signs 2 0x92868632) = box12112_27_gram15_run0 :=
  box12112_27_gram15_run0_eq

private def box12112_27_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram15_run0 0 0 2 3 (38779069145541) false).map Grid.toRows)
private def box12112_27_gram15_left : Option (Grid 12) := box12112_27_gram15_leftRows.map Grid.ofRows
private theorem box12112_27_gram15_left_eq : splitChild? row12112Orientation.signs box12112_27_gram15_run0 0 0 2 3 (38779069145541) false = box12112_27_gram15_left := by decide +kernel

private def box12112_27_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram15_run0 0 0 2 3 (38779069145541) true).map Grid.toRows)
private def box12112_27_gram15_right : Option (Grid 12) := box12112_27_gram15_rightRows.map Grid.ofRows
private theorem box12112_27_gram15_right_eq : splitChild? row12112Orientation.signs box12112_27_gram15_run0 0 0 2 3 (38779069145541) true = box12112_27_gram15_right := by decide +kernel

private def box12112_27_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram15_left.bind (run row12112Orientation.signs 7 0x9276928576839563658253828632))).map Grid.toRows)
private def box12112_27_gram16_run0 : Option (Grid 12) := box12112_27_gram16_run0Rows.map Grid.ofRows
private theorem box12112_27_gram16_run0_eq : (box12112_27_gram15_left.bind (run row12112Orientation.signs 7 0x9276928576839563658253828632)) = box12112_27_gram16_run0 := by decide +kernel

private theorem box12112_27_gram16_run : box12112_27_gram15_left.bind (run row12112Orientation.signs 7 0x9276928576839563658253828632) = box12112_27_gram16_run0 :=
  box12112_27_gram16_run0_eq

def box12112_27_gram16 : Tree 12 := .close 7 0x9276928576839563658253828632
private theorem box12112_27_gram16_checked : box12112_27_gram16.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram15_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram16_run (by decide +kernel)

private def box12112_27_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram15_right.bind (run row12112Orientation.signs 9 0x329693869276768392839362863292712130))).map Grid.toRows)
private def box12112_27_gram17_run0 : Option (Grid 12) := box12112_27_gram17_run0Rows.map Grid.ofRows
private theorem box12112_27_gram17_run0_eq : (box12112_27_gram15_right.bind (run row12112Orientation.signs 9 0x329693869276768392839362863292712130)) = box12112_27_gram17_run0 := by decide +kernel

private theorem box12112_27_gram17_run : box12112_27_gram15_right.bind (run row12112Orientation.signs 9 0x329693869276768392839362863292712130) = box12112_27_gram17_run0 :=
  box12112_27_gram17_run0_eq

def box12112_27_gram17 : Tree 12 := .close 9 0x329693869276768392839362863292712130
private theorem box12112_27_gram17_checked : box12112_27_gram17.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram15_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram17_run (by decide +kernel)

def box12112_27_gram15 : Tree 12 := .split 2 0x92868632 2 3 (38779069145541) box12112_27_gram16 box12112_27_gram17
private theorem box12112_27_gram15_checked : box12112_27_gram15.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram13_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram15_run box12112_27_gram15_left_eq box12112_27_gram15_right_eq box12112_27_gram16_checked box12112_27_gram17_checked

def box12112_27_gram13 : Tree 12 := .split 6 0x958293729362928672838632 3 6 (-85460566542141) box12112_27_gram14 box12112_27_gram15
private theorem box12112_27_gram13_checked : box12112_27_gram13.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram11_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram13_run box12112_27_gram13_left_eq box12112_27_gram13_right_eq box12112_27_gram14_checked box12112_27_gram15_checked

def box12112_27_gram11 : Tree 12 := .split 4 0x9271728365322130 2 8 (-128862640215549) box12112_27_gram12 box12112_27_gram13
private theorem box12112_27_gram11_checked : box12112_27_gram11.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram10_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram11_run box12112_27_gram11_left_eq box12112_27_gram11_right_eq box12112_27_gram12_checked box12112_27_gram13_checked

private def box12112_27_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram10_right.bind (run row12112Orientation.signs 15 0x928595636592958295629362927172969286768372838632653292712130))).map Grid.toRows)
private def box12112_27_gram18_run0 : Option (Grid 12) := box12112_27_gram18_run0Rows.map Grid.ofRows
private theorem box12112_27_gram18_run0_eq : (box12112_27_gram10_right.bind (run row12112Orientation.signs 15 0x928595636592958295629362927172969286768372838632653292712130)) = box12112_27_gram18_run0 := by decide +kernel

private theorem box12112_27_gram18_run : box12112_27_gram10_right.bind (run row12112Orientation.signs 15 0x928595636592958295629362927172969286768372838632653292712130) = box12112_27_gram18_run0 :=
  box12112_27_gram18_run0_eq

def box12112_27_gram18 : Tree 12 := .close 15 0x928595636592958295629362927172969286768372838632653292712130
private theorem box12112_27_gram18_checked : box12112_27_gram18.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram10_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram18_run (by decide +kernel)

def box12112_27_gram10 : Tree 12 := .split 1 0x8673 2 3 (49328053552879) box12112_27_gram11 box12112_27_gram18
private theorem box12112_27_gram10_checked : box12112_27_gram10.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram8_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram10_run box12112_27_gram10_left_eq box12112_27_gram10_right_eq box12112_27_gram11_checked box12112_27_gram18_checked

def box12112_27_gram8 : Tree 12 := .split 0 0x0 3 6 (-97237388637249) box12112_27_gram9 box12112_27_gram10
private theorem box12112_27_gram8_checked : box12112_27_gram8.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram6_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram8_run box12112_27_gram8_left_eq box12112_27_gram8_right_eq box12112_27_gram9_checked box12112_27_gram10_checked

def box12112_27_gram6 : Tree 12 := .split 2 0x72832130 2 8 (-145470156004025) box12112_27_gram7 box12112_27_gram8
private theorem box12112_27_gram6_checked : box12112_27_gram6.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram5_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram6_run box12112_27_gram6_left_eq box12112_27_gram6_right_eq box12112_27_gram7_checked box12112_27_gram8_checked

private def box12112_27_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram5_right.bind (run row12112Orientation.signs 9 0x729692767683728372638632927121306320))).map Grid.toRows)
private def box12112_27_gram19_run0 : Option (Grid 12) := box12112_27_gram19_run0Rows.map Grid.ofRows
private theorem box12112_27_gram19_run0_eq : (box12112_27_gram5_right.bind (run row12112Orientation.signs 9 0x729692767683728372638632927121306320)) = box12112_27_gram19_run0 := by decide +kernel

private theorem box12112_27_gram19_run : box12112_27_gram5_right.bind (run row12112Orientation.signs 9 0x729692767683728372638632927121306320) = box12112_27_gram19_run0 :=
  box12112_27_gram19_run0_eq

def box12112_27_gram19 : Tree 12 := .close 9 0x729692767683728372638632927121306320
private theorem box12112_27_gram19_checked : box12112_27_gram19.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram5_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram19_run (by decide +kernel)

def box12112_27_gram5 : Tree 12 := .split 1 0x7263 2 3 (70426022367554) box12112_27_gram6 box12112_27_gram19
private theorem box12112_27_gram5_checked : box12112_27_gram5.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram3_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram5_run box12112_27_gram5_left_eq box12112_27_gram5_right_eq box12112_27_gram6_checked box12112_27_gram19_checked

def box12112_27_gram3 : Tree 12 := .split 1 0x7283 3 6 (-120791032827466) box12112_27_gram4 box12112_27_gram5
private theorem box12112_27_gram3_checked : box12112_27_gram3.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram2_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram3_run box12112_27_gram3_left_eq box12112_27_gram3_right_eq box12112_27_gram4_checked box12112_27_gram5_checked

private theorem box12112_27_gram20_run : box12112_27_gram2_right.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram2_right :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram2_right

private def box12112_27_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram2_right 0 0 3 6 (-120791032827466) false).map Grid.toRows)
private def box12112_27_gram20_left : Option (Grid 12) := box12112_27_gram20_leftRows.map Grid.ofRows
private theorem box12112_27_gram20_left_eq : splitChild? row12112Orientation.signs box12112_27_gram2_right 0 0 3 6 (-120791032827466) false = box12112_27_gram20_left := by decide +kernel

private def box12112_27_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram2_right 0 0 3 6 (-120791032827466) true).map Grid.toRows)
private def box12112_27_gram20_right : Option (Grid 12) := box12112_27_gram20_rightRows.map Grid.ofRows
private theorem box12112_27_gram20_right_eq : splitChild? row12112Orientation.signs box12112_27_gram2_right 0 0 3 6 (-120791032827466) true = box12112_27_gram20_right := by decide +kernel

private def box12112_27_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram20_left.bind (run row12112Orientation.signs 18 0x326086302130b376a2b57683b873b562653260323260863086736173b263b36260323260))).map Grid.toRows)
private def box12112_27_gram21_run0 : Option (Grid 12) := box12112_27_gram21_run0Rows.map Grid.ofRows
private theorem box12112_27_gram21_run0_eq : (box12112_27_gram20_left.bind (run row12112Orientation.signs 18 0x326086302130b376a2b57683b873b562653260323260863086736173b263b36260323260)) = box12112_27_gram21_run0 := by decide +kernel

private theorem box12112_27_gram21_run : box12112_27_gram20_left.bind (run row12112Orientation.signs 18 0x326086302130b376a2b57683b873b562653260323260863086736173b263b36260323260) = box12112_27_gram21_run0 :=
  box12112_27_gram21_run0_eq

private def box12112_27_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram21_run0 0 0 2 8 (-70242604582639) false).map Grid.toRows)
private def box12112_27_gram21_left : Option (Grid 12) := box12112_27_gram21_leftRows.map Grid.ofRows
private theorem box12112_27_gram21_left_eq : splitChild? row12112Orientation.signs box12112_27_gram21_run0 0 0 2 8 (-70242604582639) false = box12112_27_gram21_left := by decide +kernel

private def box12112_27_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram21_run0 0 0 2 8 (-70242604582639) true).map Grid.toRows)
private def box12112_27_gram21_right : Option (Grid 12) := box12112_27_gram21_rightRows.map Grid.ofRows
private theorem box12112_27_gram21_right_eq : splitChild? row12112Orientation.signs box12112_27_gram21_run0 0 0 2 8 (-70242604582639) true = box12112_27_gram21_right := by decide +kernel

private def box12112_27_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram21_left.bind (run row12112Orientation.signs 9 0x639886739362639892868673639893768632))).map Grid.toRows)
private def box12112_27_gram22_run0 : Option (Grid 12) := box12112_27_gram22_run0Rows.map Grid.ofRows
private theorem box12112_27_gram22_run0_eq : (box12112_27_gram21_left.bind (run row12112Orientation.signs 9 0x639886739362639892868673639893768632)) = box12112_27_gram22_run0 := by decide +kernel

private theorem box12112_27_gram22_run : box12112_27_gram21_left.bind (run row12112Orientation.signs 9 0x639886739362639892868673639893768632) = box12112_27_gram22_run0 :=
  box12112_27_gram22_run0_eq

def box12112_27_gram22 : Tree 12 := .close 9 0x639886739362639892868673639893768632
private theorem box12112_27_gram22_checked : box12112_27_gram22.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram21_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram22_run (by decide +kernel)

private def box12112_27_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram21_right.bind (run row12112Orientation.signs 32 0x843242818431432143104210408121808130816386528170613084ba639893b6b98565b3b87380737063958286526398b38793b665b3b87386736398b38793b692b6b98542859582b852a852))).map Grid.toRows)
private def box12112_27_gram23_run0 : Option (Grid 12) := box12112_27_gram23_run0Rows.map Grid.ofRows
private theorem box12112_27_gram23_run0_eq : (box12112_27_gram21_right.bind (run row12112Orientation.signs 32 0x843242818431432143104210408121808130816386528170613084ba639893b6b98565b3b87380737063958286526398b38793b665b3b87386736398b38793b692b6b98542859582b852a852)) = box12112_27_gram23_run0 := by decide +kernel

private def box12112_27_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram23_run0.bind (run row12112Orientation.signs 6 0x843242818431432143104210))).map Grid.toRows)
private def box12112_27_gram23_run32 : Option (Grid 12) := box12112_27_gram23_run32Rows.map Grid.ofRows
private theorem box12112_27_gram23_run32_eq : (box12112_27_gram23_run0.bind (run row12112Orientation.signs 6 0x843242818431432143104210)) = box12112_27_gram23_run32 := by decide +kernel

private theorem box12112_27_gram23_run : box12112_27_gram21_right.bind (run row12112Orientation.signs 38 0x843242818431432143104210408121808130816386528170613084ba639893b6b98565b3b87380737063958286526398b38793b665b3b87386736398b38793b692b6b98542859582b852a852) = box12112_27_gram23_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0x843242818431432143104210408121808130816386528170613084ba639893b6b98565b3b87380737063958286526398b38793b665b3b87386736398b38793b692b6b98542859582b852a852 box12112_27_gram23_run0_eq (box12112_27_gram23_run32_eq)

def box12112_27_gram23 : Tree 12 := .close 38 0x843242818431432143104210408121808130816386528170613084ba639893b6b98565b3b87380737063958286526398b38793b665b3b87386736398b38793b692b6b98542859582b852a852
private theorem box12112_27_gram23_checked : box12112_27_gram23.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram21_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram23_run (by decide +kernel)

def box12112_27_gram21 : Tree 12 := .split 18 0x326086302130b376a2b57683b873b562653260323260863086736173b263b36260323260 2 8 (-70242604582639) box12112_27_gram22 box12112_27_gram23
private theorem box12112_27_gram21_checked : box12112_27_gram21.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram20_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram21_run box12112_27_gram21_left_eq box12112_27_gram21_right_eq box12112_27_gram22_checked box12112_27_gram23_checked

private def box12112_27_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram20_right.bind (run row12112Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12112_27_gram24_run0 : Option (Grid 12) := box12112_27_gram24_run0Rows.map Grid.ofRows
private theorem box12112_27_gram24_run0_eq : (box12112_27_gram20_right.bind (run row12112Orientation.signs 1 0x7263)) = box12112_27_gram24_run0 := by decide +kernel

private theorem box12112_27_gram24_run : box12112_27_gram20_right.bind (run row12112Orientation.signs 1 0x7263) = box12112_27_gram24_run0 :=
  box12112_27_gram24_run0_eq

private def box12112_27_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram24_run0 0 0 2 3 (70426022367554) false).map Grid.toRows)
private def box12112_27_gram24_left : Option (Grid 12) := box12112_27_gram24_leftRows.map Grid.ofRows
private theorem box12112_27_gram24_left_eq : splitChild? row12112Orientation.signs box12112_27_gram24_run0 0 0 2 3 (70426022367554) false = box12112_27_gram24_left := by decide +kernel

private def box12112_27_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram24_run0 0 0 2 3 (70426022367554) true).map Grid.toRows)
private def box12112_27_gram24_right : Option (Grid 12) := box12112_27_gram24_rightRows.map Grid.ofRows
private theorem box12112_27_gram24_right_eq : splitChild? row12112Orientation.signs box12112_27_gram24_run0 0 0 2 3 (70426022367554) true = box12112_27_gram24_right := by decide +kernel

private theorem box12112_27_gram25_run : box12112_27_gram24_left.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram24_left :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram24_left

private def box12112_27_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram24_left 0 0 2 8 (-70242604582639) false).map Grid.toRows)
private def box12112_27_gram25_left : Option (Grid 12) := box12112_27_gram25_leftRows.map Grid.ofRows
private theorem box12112_27_gram25_left_eq : splitChild? row12112Orientation.signs box12112_27_gram24_left 0 0 2 8 (-70242604582639) false = box12112_27_gram25_left := by decide +kernel

private def box12112_27_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram24_left 0 0 2 8 (-70242604582639) true).map Grid.toRows)
private def box12112_27_gram25_right : Option (Grid 12) := box12112_27_gram25_rightRows.map Grid.ofRows
private theorem box12112_27_gram25_right_eq : splitChild? row12112Orientation.signs box12112_27_gram24_left 0 0 2 8 (-70242604582639) true = box12112_27_gram25_right := by decide +kernel

private theorem box12112_27_gram26_run : box12112_27_gram25_left.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram25_left :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram25_left

private def box12112_27_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram25_left 0 0 3 6 (-97237388637249) false).map Grid.toRows)
private def box12112_27_gram26_left : Option (Grid 12) := box12112_27_gram26_leftRows.map Grid.ofRows
private theorem box12112_27_gram26_left_eq : splitChild? row12112Orientation.signs box12112_27_gram25_left 0 0 3 6 (-97237388637249) false = box12112_27_gram26_left := by decide +kernel

private def box12112_27_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram25_left 0 0 3 6 (-97237388637249) true).map Grid.toRows)
private def box12112_27_gram26_right : Option (Grid 12) := box12112_27_gram26_rightRows.map Grid.ofRows
private theorem box12112_27_gram26_right_eq : splitChild? row12112Orientation.signs box12112_27_gram25_left 0 0 3 6 (-97237388637249) true = box12112_27_gram26_right := by decide +kernel

private def box12112_27_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram26_left.bind (run row12112Orientation.signs 2 0x86736173))).map Grid.toRows)
private def box12112_27_gram27_run0 : Option (Grid 12) := box12112_27_gram27_run0Rows.map Grid.ofRows
private theorem box12112_27_gram27_run0_eq : (box12112_27_gram26_left.bind (run row12112Orientation.signs 2 0x86736173)) = box12112_27_gram27_run0 := by decide +kernel

private theorem box12112_27_gram27_run : box12112_27_gram26_left.bind (run row12112Orientation.signs 2 0x86736173) = box12112_27_gram27_run0 :=
  box12112_27_gram27_run0_eq

private def box12112_27_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram27_run0 0 0 2 3 (49328053552879) false).map Grid.toRows)
private def box12112_27_gram27_left : Option (Grid 12) := box12112_27_gram27_leftRows.map Grid.ofRows
private theorem box12112_27_gram27_left_eq : splitChild? row12112Orientation.signs box12112_27_gram27_run0 0 0 2 3 (49328053552879) false = box12112_27_gram27_left := by decide +kernel

private def box12112_27_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram27_run0 0 0 2 3 (49328053552879) true).map Grid.toRows)
private def box12112_27_gram27_right : Option (Grid 12) := box12112_27_gram27_rightRows.map Grid.ofRows
private theorem box12112_27_gram27_right_eq : splitChild? row12112Orientation.signs box12112_27_gram27_run0 0 0 2 3 (49328053552879) true = box12112_27_gram27_right := by decide +kernel

private def box12112_27_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram27_left.bind (run row12112Orientation.signs 3 0x613060322130))).map Grid.toRows)
private def box12112_27_gram28_run0 : Option (Grid 12) := box12112_27_gram28_run0Rows.map Grid.ofRows
private theorem box12112_27_gram28_run0_eq : (box12112_27_gram27_left.bind (run row12112Orientation.signs 3 0x613060322130)) = box12112_27_gram28_run0 := by decide +kernel

private theorem box12112_27_gram28_run : box12112_27_gram27_left.bind (run row12112Orientation.signs 3 0x613060322130) = box12112_27_gram28_run0 :=
  box12112_27_gram28_run0_eq

private def box12112_27_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram28_run0 0 0 2 8 (-91248864504856) false).map Grid.toRows)
private def box12112_27_gram28_left : Option (Grid 12) := box12112_27_gram28_leftRows.map Grid.ofRows
private theorem box12112_27_gram28_left_eq : splitChild? row12112Orientation.signs box12112_27_gram28_run0 0 0 2 8 (-91248864504856) false = box12112_27_gram28_left := by decide +kernel

private def box12112_27_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram28_run0 0 0 2 8 (-91248864504856) true).map Grid.toRows)
private def box12112_27_gram28_right : Option (Grid 12) := box12112_27_gram28_rightRows.map Grid.ofRows
private theorem box12112_27_gram28_right_eq : splitChild? row12112Orientation.signs box12112_27_gram28_run0 0 0 2 8 (-91248864504856) true = box12112_27_gram28_right := by decide +kernel

private def box12112_27_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram28_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_27_gram29_run0 : Option (Grid 12) := box12112_27_gram29_run0Rows.map Grid.ofRows
private theorem box12112_27_gram29_run0_eq : (box12112_27_gram28_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_27_gram29_run0 := by decide +kernel

private theorem box12112_27_gram29_run : box12112_27_gram28_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_27_gram29_run0 :=
  box12112_27_gram29_run0_eq

private def box12112_27_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram29_run0 0 0 3 6 (-109014210732358) false).map Grid.toRows)
private def box12112_27_gram29_left : Option (Grid 12) := box12112_27_gram29_leftRows.map Grid.ofRows
private theorem box12112_27_gram29_left_eq : splitChild? row12112Orientation.signs box12112_27_gram29_run0 0 0 3 6 (-109014210732358) false = box12112_27_gram29_left := by decide +kernel

private def box12112_27_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram29_run0 0 0 3 6 (-109014210732358) true).map Grid.toRows)
private def box12112_27_gram29_right : Option (Grid 12) := box12112_27_gram29_rightRows.map Grid.ofRows
private theorem box12112_27_gram29_right_eq : splitChild? row12112Orientation.signs box12112_27_gram29_run0 0 0 3 6 (-109014210732358) true = box12112_27_gram29_right := by decide +kernel

private def box12112_27_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram29_left.bind (run row12112Orientation.signs 10 0x3298927693659582658293729286768386738632))).map Grid.toRows)
private def box12112_27_gram30_run0 : Option (Grid 12) := box12112_27_gram30_run0Rows.map Grid.ofRows
private theorem box12112_27_gram30_run0_eq : (box12112_27_gram29_left.bind (run row12112Orientation.signs 10 0x3298927693659582658293729286768386738632)) = box12112_27_gram30_run0 := by decide +kernel

private theorem box12112_27_gram30_run : box12112_27_gram29_left.bind (run row12112Orientation.signs 10 0x3298927693659582658293729286768386738632) = box12112_27_gram30_run0 :=
  box12112_27_gram30_run0_eq

def box12112_27_gram30 : Tree 12 := .close 10 0x3298927693659582658293729286768386738632
private theorem box12112_27_gram30_checked : box12112_27_gram30.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram29_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram30_run (by decide +kernel)

private def box12112_27_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram29_right.bind (run row12112Orientation.signs 7 0x6398936595829372928686326532))).map Grid.toRows)
private def box12112_27_gram31_run0 : Option (Grid 12) := box12112_27_gram31_run0Rows.map Grid.ofRows
private theorem box12112_27_gram31_run0_eq : (box12112_27_gram29_right.bind (run row12112Orientation.signs 7 0x6398936595829372928686326532)) = box12112_27_gram31_run0 := by decide +kernel

private theorem box12112_27_gram31_run : box12112_27_gram29_right.bind (run row12112Orientation.signs 7 0x6398936595829372928686326532) = box12112_27_gram31_run0 :=
  box12112_27_gram31_run0_eq

def box12112_27_gram31 : Tree 12 := .close 7 0x6398936595829372928686326532
private theorem box12112_27_gram31_checked : box12112_27_gram31.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram29_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram31_run (by decide +kernel)

def box12112_27_gram29 : Tree 12 := .split 1 0x7283 3 6 (-109014210732358) box12112_27_gram30 box12112_27_gram31
private theorem box12112_27_gram29_checked : box12112_27_gram29.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram28_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram29_run box12112_27_gram29_left_eq box12112_27_gram29_right_eq box12112_27_gram30_checked box12112_27_gram31_checked

private def box12112_27_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram28_right.bind (run row12112Orientation.signs 25 0x4396938464834382843284314310428184314231403121804310421040314310438140318132438121808132428581638632))).map Grid.toRows)
private def box12112_27_gram32_run0 : Option (Grid 12) := box12112_27_gram32_run0Rows.map Grid.ofRows
private theorem box12112_27_gram32_run0_eq : (box12112_27_gram28_right.bind (run row12112Orientation.signs 25 0x4396938464834382843284314310428184314231403121804310421040314310438140318132438121808132428581638632)) = box12112_27_gram32_run0 := by decide +kernel

private theorem box12112_27_gram32_run : box12112_27_gram28_right.bind (run row12112Orientation.signs 25 0x4396938464834382843284314310428184314231403121804310421040314310438140318132438121808132428581638632) = box12112_27_gram32_run0 :=
  box12112_27_gram32_run0_eq

def box12112_27_gram32 : Tree 12 := .close 25 0x4396938464834382843284314310428184314231403121804310421040314310438140318132438121808132428581638632
private theorem box12112_27_gram32_checked : box12112_27_gram32.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram28_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram32_run (by decide +kernel)

def box12112_27_gram28 : Tree 12 := .split 3 0x613060322130 2 8 (-91248864504856) box12112_27_gram29 box12112_27_gram32
private theorem box12112_27_gram28_checked : box12112_27_gram28.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram27_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram28_run box12112_27_gram28_left_eq box12112_27_gram28_right_eq box12112_27_gram29_checked box12112_27_gram32_checked

private def box12112_27_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram27_right.bind (run row12112Orientation.signs 15 0x639886739362927163989182936281639271613092867283863260322130))).map Grid.toRows)
private def box12112_27_gram33_run0 : Option (Grid 12) := box12112_27_gram33_run0Rows.map Grid.ofRows
private theorem box12112_27_gram33_run0_eq : (box12112_27_gram27_right.bind (run row12112Orientation.signs 15 0x639886739362927163989182936281639271613092867283863260322130)) = box12112_27_gram33_run0 := by decide +kernel

private theorem box12112_27_gram33_run : box12112_27_gram27_right.bind (run row12112Orientation.signs 15 0x639886739362927163989182936281639271613092867283863260322130) = box12112_27_gram33_run0 :=
  box12112_27_gram33_run0_eq

def box12112_27_gram33 : Tree 12 := .close 15 0x639886739362927163989182936281639271613092867283863260322130
private theorem box12112_27_gram33_checked : box12112_27_gram33.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram27_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram33_run (by decide +kernel)

def box12112_27_gram27 : Tree 12 := .split 2 0x86736173 2 3 (49328053552879) box12112_27_gram28 box12112_27_gram33
private theorem box12112_27_gram27_checked : box12112_27_gram27.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram26_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram27_run box12112_27_gram27_left_eq box12112_27_gram27_right_eq box12112_27_gram28_checked box12112_27_gram33_checked

private def box12112_27_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram26_right.bind (run row12112Orientation.signs 1 0x8673))).map Grid.toRows)
private def box12112_27_gram34_run0 : Option (Grid 12) := box12112_27_gram34_run0Rows.map Grid.ofRows
private theorem box12112_27_gram34_run0_eq : (box12112_27_gram26_right.bind (run row12112Orientation.signs 1 0x8673)) = box12112_27_gram34_run0 := by decide +kernel

private theorem box12112_27_gram34_run : box12112_27_gram26_right.bind (run row12112Orientation.signs 1 0x8673) = box12112_27_gram34_run0 :=
  box12112_27_gram34_run0_eq

private def box12112_27_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram34_run0 0 0 2 3 (49328053552879) false).map Grid.toRows)
private def box12112_27_gram34_left : Option (Grid 12) := box12112_27_gram34_leftRows.map Grid.ofRows
private theorem box12112_27_gram34_left_eq : splitChild? row12112Orientation.signs box12112_27_gram34_run0 0 0 2 3 (49328053552879) false = box12112_27_gram34_left := by decide +kernel

private def box12112_27_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram34_run0 0 0 2 3 (49328053552879) true).map Grid.toRows)
private def box12112_27_gram34_right : Option (Grid 12) := box12112_27_gram34_rightRows.map Grid.ofRows
private theorem box12112_27_gram34_right_eq : splitChild? row12112Orientation.signs box12112_27_gram34_run0 0 0 2 3 (49328053552879) true = box12112_27_gram34_right := by decide +kernel

private def box12112_27_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram34_left.bind (run row12112Orientation.signs 4 0x6132613060322130))).map Grid.toRows)
private def box12112_27_gram35_run0 : Option (Grid 12) := box12112_27_gram35_run0Rows.map Grid.ofRows
private theorem box12112_27_gram35_run0_eq : (box12112_27_gram34_left.bind (run row12112Orientation.signs 4 0x6132613060322130)) = box12112_27_gram35_run0 := by decide +kernel

private theorem box12112_27_gram35_run : box12112_27_gram34_left.bind (run row12112Orientation.signs 4 0x6132613060322130) = box12112_27_gram35_run0 :=
  box12112_27_gram35_run0_eq

private def box12112_27_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram35_run0 0 0 2 8 (-91248864504856) false).map Grid.toRows)
private def box12112_27_gram35_left : Option (Grid 12) := box12112_27_gram35_leftRows.map Grid.ofRows
private theorem box12112_27_gram35_left_eq : splitChild? row12112Orientation.signs box12112_27_gram35_run0 0 0 2 8 (-91248864504856) false = box12112_27_gram35_left := by decide +kernel

private def box12112_27_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram35_run0 0 0 2 8 (-91248864504856) true).map Grid.toRows)
private def box12112_27_gram35_right : Option (Grid 12) := box12112_27_gram35_rightRows.map Grid.ofRows
private theorem box12112_27_gram35_right_eq : splitChild? row12112Orientation.signs box12112_27_gram35_run0 0 0 2 8 (-91248864504856) true = box12112_27_gram35_right := by decide +kernel

private def box12112_27_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram35_left.bind (run row12112Orientation.signs 3 0x928772835382))).map Grid.toRows)
private def box12112_27_gram36_run0 : Option (Grid 12) := box12112_27_gram36_run0Rows.map Grid.ofRows
private theorem box12112_27_gram36_run0_eq : (box12112_27_gram35_left.bind (run row12112Orientation.signs 3 0x928772835382)) = box12112_27_gram36_run0 := by decide +kernel

private theorem box12112_27_gram36_run : box12112_27_gram35_left.bind (run row12112Orientation.signs 3 0x928772835382) = box12112_27_gram36_run0 :=
  box12112_27_gram36_run0_eq

private def box12112_27_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram36_run0 0 0 3 6 (-85460566542141) false).map Grid.toRows)
private def box12112_27_gram36_left : Option (Grid 12) := box12112_27_gram36_leftRows.map Grid.ofRows
private theorem box12112_27_gram36_left_eq : splitChild? row12112Orientation.signs box12112_27_gram36_run0 0 0 3 6 (-85460566542141) false = box12112_27_gram36_left := by decide +kernel

private def box12112_27_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram36_run0 0 0 3 6 (-85460566542141) true).map Grid.toRows)
private def box12112_27_gram36_right : Option (Grid 12) := box12112_27_gram36_rightRows.map Grid.ofRows
private theorem box12112_27_gram36_right_eq : splitChild? row12112Orientation.signs box12112_27_gram36_run0 0 0 3 6 (-85460566542141) true = box12112_27_gram36_right := by decide +kernel

private def box12112_27_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram36_left.bind (run row12112Orientation.signs 15 0x639886326398863263989365863265326398936595829362928686326532))).map Grid.toRows)
private def box12112_27_gram37_run0 : Option (Grid 12) := box12112_27_gram37_run0Rows.map Grid.ofRows
private theorem box12112_27_gram37_run0_eq : (box12112_27_gram36_left.bind (run row12112Orientation.signs 15 0x639886326398863263989365863265326398936595829362928686326532)) = box12112_27_gram37_run0 := by decide +kernel

private theorem box12112_27_gram37_run : box12112_27_gram36_left.bind (run row12112Orientation.signs 15 0x639886326398863263989365863265326398936595829362928686326532) = box12112_27_gram37_run0 :=
  box12112_27_gram37_run0_eq

def box12112_27_gram37 : Tree 12 := .close 15 0x639886326398863263989365863265326398936595829362928686326532
private theorem box12112_27_gram37_checked : box12112_27_gram37.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram36_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram37_run (by decide +kernel)

private theorem box12112_27_gram38_run : box12112_27_gram36_right.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram36_right :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram36_right

private def box12112_27_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram36_right 0 0 2 3 (38779069145541) false).map Grid.toRows)
private def box12112_27_gram38_left : Option (Grid 12) := box12112_27_gram38_leftRows.map Grid.ofRows
private theorem box12112_27_gram38_left_eq : splitChild? row12112Orientation.signs box12112_27_gram36_right 0 0 2 3 (38779069145541) false = box12112_27_gram38_left := by decide +kernel

private def box12112_27_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram36_right 0 0 2 3 (38779069145541) true).map Grid.toRows)
private def box12112_27_gram38_right : Option (Grid 12) := box12112_27_gram38_rightRows.map Grid.ofRows
private theorem box12112_27_gram38_right_eq : splitChild? row12112Orientation.signs box12112_27_gram36_right 0 0 2 3 (38779069145541) true = box12112_27_gram38_right := by decide +kernel

private def box12112_27_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram38_left.bind (run row12112Orientation.signs 10 0x9862863282969276928393629286768372838632))).map Grid.toRows)
private def box12112_27_gram39_run0 : Option (Grid 12) := box12112_27_gram39_run0Rows.map Grid.ofRows
private theorem box12112_27_gram39_run0_eq : (box12112_27_gram38_left.bind (run row12112Orientation.signs 10 0x9862863282969276928393629286768372838632)) = box12112_27_gram39_run0 := by decide +kernel

private theorem box12112_27_gram39_run : box12112_27_gram38_left.bind (run row12112Orientation.signs 10 0x9862863282969276928393629286768372838632) = box12112_27_gram39_run0 :=
  box12112_27_gram39_run0_eq

def box12112_27_gram39 : Tree 12 := .close 10 0x9862863282969276928393629286768372838632
private theorem box12112_27_gram39_checked : box12112_27_gram39.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram38_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram39_run (by decide +kernel)

private def box12112_27_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram38_right.bind (run row12112Orientation.signs 11 0x97629287729692867683928372839362863292712130))).map Grid.toRows)
private def box12112_27_gram40_run0 : Option (Grid 12) := box12112_27_gram40_run0Rows.map Grid.ofRows
private theorem box12112_27_gram40_run0_eq : (box12112_27_gram38_right.bind (run row12112Orientation.signs 11 0x97629287729692867683928372839362863292712130)) = box12112_27_gram40_run0 := by decide +kernel

private theorem box12112_27_gram40_run : box12112_27_gram38_right.bind (run row12112Orientation.signs 11 0x97629287729692867683928372839362863292712130) = box12112_27_gram40_run0 :=
  box12112_27_gram40_run0_eq

def box12112_27_gram40 : Tree 12 := .close 11 0x97629287729692867683928372839362863292712130
private theorem box12112_27_gram40_checked : box12112_27_gram40.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram38_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram40_run (by decide +kernel)

def box12112_27_gram38 : Tree 12 := .split 0 0x0 2 3 (38779069145541) box12112_27_gram39 box12112_27_gram40
private theorem box12112_27_gram38_checked : box12112_27_gram38.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram36_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram38_run box12112_27_gram38_left_eq box12112_27_gram38_right_eq box12112_27_gram39_checked box12112_27_gram40_checked

def box12112_27_gram36 : Tree 12 := .split 3 0x928772835382 3 6 (-85460566542141) box12112_27_gram37 box12112_27_gram38
private theorem box12112_27_gram36_checked : box12112_27_gram36.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram35_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram36_run box12112_27_gram36_left_eq box12112_27_gram36_right_eq box12112_27_gram37_checked box12112_27_gram38_checked

private def box12112_27_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram35_right.bind (run row12112Orientation.signs 29 0x82646483428384634263864364824382843284314310428184314231403121804310421040314310438140318132438121808132428581638632))).map Grid.toRows)
private def box12112_27_gram41_run0 : Option (Grid 12) := box12112_27_gram41_run0Rows.map Grid.ofRows
private theorem box12112_27_gram41_run0_eq : (box12112_27_gram35_right.bind (run row12112Orientation.signs 29 0x82646483428384634263864364824382843284314310428184314231403121804310421040314310438140318132438121808132428581638632)) = box12112_27_gram41_run0 := by decide +kernel

private theorem box12112_27_gram41_run : box12112_27_gram35_right.bind (run row12112Orientation.signs 29 0x82646483428384634263864364824382843284314310428184314231403121804310421040314310438140318132438121808132428581638632) = box12112_27_gram41_run0 :=
  box12112_27_gram41_run0_eq

def box12112_27_gram41 : Tree 12 := .close 29 0x82646483428384634263864364824382843284314310428184314231403121804310421040314310438140318132438121808132428581638632
private theorem box12112_27_gram41_checked : box12112_27_gram41.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram35_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram41_run (by decide +kernel)

def box12112_27_gram35 : Tree 12 := .split 4 0x6132613060322130 2 8 (-91248864504856) box12112_27_gram36 box12112_27_gram41
private theorem box12112_27_gram35_checked : box12112_27_gram35.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram34_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram35_run box12112_27_gram35_left_eq box12112_27_gram35_right_eq box12112_27_gram36_checked box12112_27_gram41_checked

private def box12112_27_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram34_right.bind (run row12112Orientation.signs 3 0x613060322130))).map Grid.toRows)
private def box12112_27_gram42_run0 : Option (Grid 12) := box12112_27_gram42_run0Rows.map Grid.ofRows
private theorem box12112_27_gram42_run0_eq : (box12112_27_gram34_right.bind (run row12112Orientation.signs 3 0x613060322130)) = box12112_27_gram42_run0 := by decide +kernel

private theorem box12112_27_gram42_run : box12112_27_gram34_right.bind (run row12112Orientation.signs 3 0x613060322130) = box12112_27_gram42_run0 :=
  box12112_27_gram42_run0_eq

private def box12112_27_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram42_run0 0 0 2 8 (-91248864504856) false).map Grid.toRows)
private def box12112_27_gram42_left : Option (Grid 12) := box12112_27_gram42_leftRows.map Grid.ofRows
private theorem box12112_27_gram42_left_eq : splitChild? row12112Orientation.signs box12112_27_gram42_run0 0 0 2 8 (-91248864504856) false = box12112_27_gram42_left := by decide +kernel

private def box12112_27_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram42_run0 0 0 2 8 (-91248864504856) true).map Grid.toRows)
private def box12112_27_gram42_right : Option (Grid 12) := box12112_27_gram42_rightRows.map Grid.ofRows
private theorem box12112_27_gram42_right_eq : splitChild? row12112Orientation.signs box12112_27_gram42_run0 0 0 2 8 (-91248864504856) true = box12112_27_gram42_right := by decide +kernel

private def box12112_27_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram42_left.bind (run row12112Orientation.signs 9 0x927191828132816381737132928672838632))).map Grid.toRows)
private def box12112_27_gram43_run0 : Option (Grid 12) := box12112_27_gram43_run0Rows.map Grid.ofRows
private theorem box12112_27_gram43_run0_eq : (box12112_27_gram42_left.bind (run row12112Orientation.signs 9 0x927191828132816381737132928672838632)) = box12112_27_gram43_run0 := by decide +kernel

private theorem box12112_27_gram43_run : box12112_27_gram42_left.bind (run row12112Orientation.signs 9 0x927191828132816381737132928672838632) = box12112_27_gram43_run0 :=
  box12112_27_gram43_run0_eq

private def box12112_27_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram43_run0 0 0 3 6 (-85460566542141) false).map Grid.toRows)
private def box12112_27_gram43_left : Option (Grid 12) := box12112_27_gram43_leftRows.map Grid.ofRows
private theorem box12112_27_gram43_left_eq : splitChild? row12112Orientation.signs box12112_27_gram43_run0 0 0 3 6 (-85460566542141) false = box12112_27_gram43_left := by decide +kernel

private def box12112_27_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram43_run0 0 0 3 6 (-85460566542141) true).map Grid.toRows)
private def box12112_27_gram43_right : Option (Grid 12) := box12112_27_gram43_rightRows.map Grid.ofRows
private theorem box12112_27_gram43_right_eq : splitChild? row12112Orientation.signs box12112_27_gram43_run0 0 0 3 6 (-85460566542141) true = box12112_27_gram43_right := by decide +kernel

private def box12112_27_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram43_left.bind (run row12112Orientation.signs 14 0x92656593956392639582658293626398928686739562936286326532))).map Grid.toRows)
private def box12112_27_gram44_run0 : Option (Grid 12) := box12112_27_gram44_run0Rows.map Grid.ofRows
private theorem box12112_27_gram44_run0_eq : (box12112_27_gram43_left.bind (run row12112Orientation.signs 14 0x92656593956392639582658293626398928686739562936286326532)) = box12112_27_gram44_run0 := by decide +kernel

private theorem box12112_27_gram44_run : box12112_27_gram43_left.bind (run row12112Orientation.signs 14 0x92656593956392639582658293626398928686739562936286326532) = box12112_27_gram44_run0 :=
  box12112_27_gram44_run0_eq

def box12112_27_gram44 : Tree 12 := .close 14 0x92656593956392639582658293626398928686739562936286326532
private theorem box12112_27_gram44_checked : box12112_27_gram44.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram43_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram44_run (by decide +kernel)

private def box12112_27_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram43_right.bind (run row12112Orientation.signs 2 0x92868632))).map Grid.toRows)
private def box12112_27_gram45_run0 : Option (Grid 12) := box12112_27_gram45_run0Rows.map Grid.ofRows
private theorem box12112_27_gram45_run0_eq : (box12112_27_gram43_right.bind (run row12112Orientation.signs 2 0x92868632)) = box12112_27_gram45_run0 := by decide +kernel

private theorem box12112_27_gram45_run : box12112_27_gram43_right.bind (run row12112Orientation.signs 2 0x92868632) = box12112_27_gram45_run0 :=
  box12112_27_gram45_run0_eq

private def box12112_27_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram45_run0 0 0 2 3 (59877037960216) false).map Grid.toRows)
private def box12112_27_gram45_left : Option (Grid 12) := box12112_27_gram45_leftRows.map Grid.ofRows
private theorem box12112_27_gram45_left_eq : splitChild? row12112Orientation.signs box12112_27_gram45_run0 0 0 2 3 (59877037960216) false = box12112_27_gram45_left := by decide +kernel

private def box12112_27_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram45_run0 0 0 2 3 (59877037960216) true).map Grid.toRows)
private def box12112_27_gram45_right : Option (Grid 12) := box12112_27_gram45_rightRows.map Grid.ofRows
private theorem box12112_27_gram45_right_eq : splitChild? row12112Orientation.signs box12112_27_gram45_run0 0 0 2 3 (59877037960216) true = box12112_27_gram45_right := by decide +kernel

private def box12112_27_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram45_left.bind (run row12112Orientation.signs 10 0x9286928595639582658253829562936286326532))).map Grid.toRows)
private def box12112_27_gram46_run0 : Option (Grid 12) := box12112_27_gram46_run0Rows.map Grid.ofRows
private theorem box12112_27_gram46_run0_eq : (box12112_27_gram45_left.bind (run row12112Orientation.signs 10 0x9286928595639582658253829562936286326532)) = box12112_27_gram46_run0 := by decide +kernel

private theorem box12112_27_gram46_run : box12112_27_gram45_left.bind (run row12112Orientation.signs 10 0x9286928595639582658253829562936286326532) = box12112_27_gram46_run0 :=
  box12112_27_gram46_run0_eq

def box12112_27_gram46 : Tree 12 := .close 10 0x9286928595639582658253829562936286326532
private theorem box12112_27_gram46_checked : box12112_27_gram46.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram45_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram46_run (by decide +kernel)

private def box12112_27_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram45_right.bind (run row12112Orientation.signs 11 0x92769285768372839563956293628632653292712130))).map Grid.toRows)
private def box12112_27_gram47_run0 : Option (Grid 12) := box12112_27_gram47_run0Rows.map Grid.ofRows
private theorem box12112_27_gram47_run0_eq : (box12112_27_gram45_right.bind (run row12112Orientation.signs 11 0x92769285768372839563956293628632653292712130)) = box12112_27_gram47_run0 := by decide +kernel

private theorem box12112_27_gram47_run : box12112_27_gram45_right.bind (run row12112Orientation.signs 11 0x92769285768372839563956293628632653292712130) = box12112_27_gram47_run0 :=
  box12112_27_gram47_run0_eq

def box12112_27_gram47 : Tree 12 := .close 11 0x92769285768372839563956293628632653292712130
private theorem box12112_27_gram47_checked : box12112_27_gram47.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram45_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram47_run (by decide +kernel)

def box12112_27_gram45 : Tree 12 := .split 2 0x92868632 2 3 (59877037960216) box12112_27_gram46 box12112_27_gram47
private theorem box12112_27_gram45_checked : box12112_27_gram45.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram43_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram45_run box12112_27_gram45_left_eq box12112_27_gram45_right_eq box12112_27_gram46_checked box12112_27_gram47_checked

def box12112_27_gram43 : Tree 12 := .split 9 0x927191828132816381737132928672838632 3 6 (-85460566542141) box12112_27_gram44 box12112_27_gram45
private theorem box12112_27_gram43_checked : box12112_27_gram43.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram42_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram43_run box12112_27_gram43_left_eq box12112_27_gram43_right_eq box12112_27_gram44_checked box12112_27_gram45_checked

private def box12112_27_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram42_right.bind (run row12112Orientation.signs 12 0x927191825182513243819286428572835183658286328132))).map Grid.toRows)
private def box12112_27_gram48_run0 : Option (Grid 12) := box12112_27_gram48_run0Rows.map Grid.ofRows
private theorem box12112_27_gram48_run0_eq : (box12112_27_gram42_right.bind (run row12112Orientation.signs 12 0x927191825182513243819286428572835183658286328132)) = box12112_27_gram48_run0 := by decide +kernel

private theorem box12112_27_gram48_run : box12112_27_gram42_right.bind (run row12112Orientation.signs 12 0x927191825182513243819286428572835183658286328132) = box12112_27_gram48_run0 :=
  box12112_27_gram48_run0_eq

private def box12112_27_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram48_run0 0 0 3 6 (-85460566542141) false).map Grid.toRows)
private def box12112_27_gram48_left : Option (Grid 12) := box12112_27_gram48_leftRows.map Grid.ofRows
private theorem box12112_27_gram48_left_eq : splitChild? row12112Orientation.signs box12112_27_gram48_run0 0 0 3 6 (-85460566542141) false = box12112_27_gram48_left := by decide +kernel

private def box12112_27_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram48_run0 0 0 3 6 (-85460566542141) true).map Grid.toRows)
private def box12112_27_gram48_right : Option (Grid 12) := box12112_27_gram48_rightRows.map Grid.ofRows
private theorem box12112_27_gram48_right_eq : splitChild? row12112Orientation.signs box12112_27_gram48_run0 0 0 3 6 (-85460566542141) true = box12112_27_gram48_right := by decide +kernel

private def box12112_27_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram48_left.bind (run row12112Orientation.signs 12 0x829692859563958293829562936292869283936286326532))).map Grid.toRows)
private def box12112_27_gram49_run0 : Option (Grid 12) := box12112_27_gram49_run0Rows.map Grid.ofRows
private theorem box12112_27_gram49_run0_eq : (box12112_27_gram48_left.bind (run row12112Orientation.signs 12 0x829692859563958293829562936292869283936286326532)) = box12112_27_gram49_run0 := by decide +kernel

private theorem box12112_27_gram49_run : box12112_27_gram48_left.bind (run row12112Orientation.signs 12 0x829692859563958293829562936292869283936286326532) = box12112_27_gram49_run0 :=
  box12112_27_gram49_run0_eq

def box12112_27_gram49 : Tree 12 := .close 12 0x829692859563958293829562936292869283936286326532
private theorem box12112_27_gram49_checked : box12112_27_gram49.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram48_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram49_run (by decide +kernel)

private def box12112_27_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram48_right.bind (run row12112Orientation.signs 13 0x4251549895639562431092839362928365829362863265324031))).map Grid.toRows)
private def box12112_27_gram50_run0 : Option (Grid 12) := box12112_27_gram50_run0Rows.map Grid.ofRows
private theorem box12112_27_gram50_run0_eq : (box12112_27_gram48_right.bind (run row12112Orientation.signs 13 0x4251549895639562431092839362928365829362863265324031)) = box12112_27_gram50_run0 := by decide +kernel

private theorem box12112_27_gram50_run : box12112_27_gram48_right.bind (run row12112Orientation.signs 13 0x4251549895639562431092839362928365829362863265324031) = box12112_27_gram50_run0 :=
  box12112_27_gram50_run0_eq

private def box12112_27_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram50_run0 0 0 2 3 (59877037960216) false).map Grid.toRows)
private def box12112_27_gram50_left : Option (Grid 12) := box12112_27_gram50_leftRows.map Grid.ofRows
private theorem box12112_27_gram50_left_eq : splitChild? row12112Orientation.signs box12112_27_gram50_run0 0 0 2 3 (59877037960216) false = box12112_27_gram50_left := by decide +kernel

private def box12112_27_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram50_run0 0 0 2 3 (59877037960216) true).map Grid.toRows)
private def box12112_27_gram50_right : Option (Grid 12) := box12112_27_gram50_rightRows.map Grid.ofRows
private theorem box12112_27_gram50_right_eq : splitChild? row12112Orientation.signs box12112_27_gram50_run0 0 0 2 3 (59877037960216) true = box12112_27_gram50_right := by decide +kernel

private def box12112_27_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram50_left.bind (run row12112Orientation.signs 7 0x8642863284324281843143212130))).map Grid.toRows)
private def box12112_27_gram51_run0 : Option (Grid 12) := box12112_27_gram51_run0Rows.map Grid.ofRows
private theorem box12112_27_gram51_run0_eq : (box12112_27_gram50_left.bind (run row12112Orientation.signs 7 0x8642863284324281843143212130)) = box12112_27_gram51_run0 := by decide +kernel

private theorem box12112_27_gram51_run : box12112_27_gram50_left.bind (run row12112Orientation.signs 7 0x8642863284324281843143212130) = box12112_27_gram51_run0 :=
  box12112_27_gram51_run0_eq

def box12112_27_gram51 : Tree 12 := .close 7 0x8642863284324281843143212130
private theorem box12112_27_gram51_checked : box12112_27_gram51.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram50_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram51_run (by decide +kernel)

private def box12112_27_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram50_right.bind (run row12112Orientation.signs 4 0x8431842143212130))).map Grid.toRows)
private def box12112_27_gram52_run0 : Option (Grid 12) := box12112_27_gram52_run0Rows.map Grid.ofRows
private theorem box12112_27_gram52_run0_eq : (box12112_27_gram50_right.bind (run row12112Orientation.signs 4 0x8431842143212130)) = box12112_27_gram52_run0 := by decide +kernel

private theorem box12112_27_gram52_run : box12112_27_gram50_right.bind (run row12112Orientation.signs 4 0x8431842143212130) = box12112_27_gram52_run0 :=
  box12112_27_gram52_run0_eq

def box12112_27_gram52 : Tree 12 := .close 4 0x8431842143212130
private theorem box12112_27_gram52_checked : box12112_27_gram52.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram50_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram52_run (by decide +kernel)

def box12112_27_gram50 : Tree 12 := .split 13 0x4251549895639562431092839362928365829362863265324031 2 3 (59877037960216) box12112_27_gram51 box12112_27_gram52
private theorem box12112_27_gram50_checked : box12112_27_gram50.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram48_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram50_run box12112_27_gram50_left_eq box12112_27_gram50_right_eq box12112_27_gram51_checked box12112_27_gram52_checked

def box12112_27_gram48 : Tree 12 := .split 12 0x927191825182513243819286428572835183658286328132 3 6 (-85460566542141) box12112_27_gram49 box12112_27_gram50
private theorem box12112_27_gram48_checked : box12112_27_gram48.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram42_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram48_run box12112_27_gram48_left_eq box12112_27_gram48_right_eq box12112_27_gram49_checked box12112_27_gram50_checked

def box12112_27_gram42 : Tree 12 := .split 3 0x613060322130 2 8 (-91248864504856) box12112_27_gram43 box12112_27_gram48
private theorem box12112_27_gram42_checked : box12112_27_gram42.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram34_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram42_run box12112_27_gram42_left_eq box12112_27_gram42_right_eq box12112_27_gram43_checked box12112_27_gram48_checked

def box12112_27_gram34 : Tree 12 := .split 1 0x8673 2 3 (49328053552879) box12112_27_gram35 box12112_27_gram42
private theorem box12112_27_gram34_checked : box12112_27_gram34.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram26_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram34_run box12112_27_gram34_left_eq box12112_27_gram34_right_eq box12112_27_gram35_checked box12112_27_gram42_checked

def box12112_27_gram26 : Tree 12 := .split 0 0x0 3 6 (-97237388637249) box12112_27_gram27 box12112_27_gram34
private theorem box12112_27_gram26_checked : box12112_27_gram26.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram25_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram26_run box12112_27_gram26_left_eq box12112_27_gram26_right_eq box12112_27_gram27_checked box12112_27_gram34_checked

private def box12112_27_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram25_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_27_gram53_run0 : Option (Grid 12) := box12112_27_gram53_run0Rows.map Grid.ofRows
private theorem box12112_27_gram53_run0_eq : (box12112_27_gram25_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_27_gram53_run0 := by decide +kernel

private theorem box12112_27_gram53_run : box12112_27_gram25_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_27_gram53_run0 :=
  box12112_27_gram53_run0_eq

private def box12112_27_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram53_run0 0 0 3 6 (-97237388637249) false).map Grid.toRows)
private def box12112_27_gram53_left : Option (Grid 12) := box12112_27_gram53_leftRows.map Grid.ofRows
private theorem box12112_27_gram53_left_eq : splitChild? row12112Orientation.signs box12112_27_gram53_run0 0 0 3 6 (-97237388637249) false = box12112_27_gram53_left := by decide +kernel

private def box12112_27_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram53_run0 0 0 3 6 (-97237388637249) true).map Grid.toRows)
private def box12112_27_gram53_right : Option (Grid 12) := box12112_27_gram53_rightRows.map Grid.ofRows
private theorem box12112_27_gram53_right_eq : splitChild? row12112Orientation.signs box12112_27_gram53_run0 0 0 3 6 (-97237388637249) true = box12112_27_gram53_right := by decide +kernel

private def box12112_27_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram53_left.bind (run row12112Orientation.signs 1 0x7683))).map Grid.toRows)
private def box12112_27_gram54_run0 : Option (Grid 12) := box12112_27_gram54_run0Rows.map Grid.ofRows
private theorem box12112_27_gram54_run0_eq : (box12112_27_gram53_left.bind (run row12112Orientation.signs 1 0x7683)) = box12112_27_gram54_run0 := by decide +kernel

private theorem box12112_27_gram54_run : box12112_27_gram53_left.bind (run row12112Orientation.signs 1 0x7683) = box12112_27_gram54_run0 :=
  box12112_27_gram54_run0_eq

private def box12112_27_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram54_run0 0 0 2 3 (49328053552879) false).map Grid.toRows)
private def box12112_27_gram54_left : Option (Grid 12) := box12112_27_gram54_leftRows.map Grid.ofRows
private theorem box12112_27_gram54_left_eq : splitChild? row12112Orientation.signs box12112_27_gram54_run0 0 0 2 3 (49328053552879) false = box12112_27_gram54_left := by decide +kernel

private def box12112_27_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram54_run0 0 0 2 3 (49328053552879) true).map Grid.toRows)
private def box12112_27_gram54_right : Option (Grid 12) := box12112_27_gram54_rightRows.map Grid.ofRows
private theorem box12112_27_gram54_right_eq : splitChild? row12112Orientation.signs box12112_27_gram54_run0 0 0 2 3 (49328053552879) true = box12112_27_gram54_right := by decide +kernel

private def box12112_27_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram54_left.bind (run row12112Orientation.signs 13 0x9362928393759587807375627032613072838652653260322130))).map Grid.toRows)
private def box12112_27_gram55_run0 : Option (Grid 12) := box12112_27_gram55_run0Rows.map Grid.ofRows
private theorem box12112_27_gram55_run0_eq : (box12112_27_gram54_left.bind (run row12112Orientation.signs 13 0x9362928393759587807375627032613072838652653260322130)) = box12112_27_gram55_run0 := by decide +kernel

private theorem box12112_27_gram55_run : box12112_27_gram54_left.bind (run row12112Orientation.signs 13 0x9362928393759587807375627032613072838652653260322130) = box12112_27_gram55_run0 :=
  box12112_27_gram55_run0_eq

private def box12112_27_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram55_run0 0 0 2 8 (-49236344660422) false).map Grid.toRows)
private def box12112_27_gram55_left : Option (Grid 12) := box12112_27_gram55_leftRows.map Grid.ofRows
private theorem box12112_27_gram55_left_eq : splitChild? row12112Orientation.signs box12112_27_gram55_run0 0 0 2 8 (-49236344660422) false = box12112_27_gram55_left := by decide +kernel

private def box12112_27_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram55_run0 0 0 2 8 (-49236344660422) true).map Grid.toRows)
private def box12112_27_gram55_right : Option (Grid 12) := box12112_27_gram55_rightRows.map Grid.ofRows
private theorem box12112_27_gram55_right_eq : splitChild? row12112Orientation.signs box12112_27_gram55_run0 0 0 2 8 (-49236344660422) true = box12112_27_gram55_right := by decide +kernel

private def box12112_27_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram55_left.bind (run row12112Orientation.signs 14 0x70437482438284324081843174314321218081304298928381638632))).map Grid.toRows)
private def box12112_27_gram56_run0 : Option (Grid 12) := box12112_27_gram56_run0Rows.map Grid.ofRows
private theorem box12112_27_gram56_run0_eq : (box12112_27_gram55_left.bind (run row12112Orientation.signs 14 0x70437482438284324081843174314321218081304298928381638632)) = box12112_27_gram56_run0 := by decide +kernel

private theorem box12112_27_gram56_run : box12112_27_gram55_left.bind (run row12112Orientation.signs 14 0x70437482438284324081843174314321218081304298928381638632) = box12112_27_gram56_run0 :=
  box12112_27_gram56_run0_eq

def box12112_27_gram56 : Tree 12 := .close 14 0x70437482438284324081843174314321218081304298928381638632
private theorem box12112_27_gram56_checked : box12112_27_gram56.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram55_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram56_run (by decide +kernel)

private def box12112_27_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram55_right.bind (run row12112Orientation.signs 5 0x84314321218042988132))).map Grid.toRows)
private def box12112_27_gram57_run0 : Option (Grid 12) := box12112_27_gram57_run0Rows.map Grid.ofRows
private theorem box12112_27_gram57_run0_eq : (box12112_27_gram55_right.bind (run row12112Orientation.signs 5 0x84314321218042988132)) = box12112_27_gram57_run0 := by decide +kernel

private theorem box12112_27_gram57_run : box12112_27_gram55_right.bind (run row12112Orientation.signs 5 0x84314321218042988132) = box12112_27_gram57_run0 :=
  box12112_27_gram57_run0_eq

def box12112_27_gram57 : Tree 12 := .close 5 0x84314321218042988132
private theorem box12112_27_gram57_checked : box12112_27_gram57.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram55_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram57_run (by decide +kernel)

def box12112_27_gram55 : Tree 12 := .split 13 0x9362928393759587807375627032613072838652653260322130 2 8 (-49236344660422) box12112_27_gram56 box12112_27_gram57
private theorem box12112_27_gram55_checked : box12112_27_gram55.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram54_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram55_run box12112_27_gram55_left_eq box12112_27_gram55_right_eq box12112_27_gram56_checked box12112_27_gram57_checked

private def box12112_27_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram54_right.bind (run row12112Orientation.signs 6 0x843184214321421081322130))).map Grid.toRows)
private def box12112_27_gram58_run0 : Option (Grid 12) := box12112_27_gram58_run0Rows.map Grid.ofRows
private theorem box12112_27_gram58_run0_eq : (box12112_27_gram54_right.bind (run row12112Orientation.signs 6 0x843184214321421081322130)) = box12112_27_gram58_run0 := by decide +kernel

private theorem box12112_27_gram58_run : box12112_27_gram54_right.bind (run row12112Orientation.signs 6 0x843184214321421081322130) = box12112_27_gram58_run0 :=
  box12112_27_gram58_run0_eq

def box12112_27_gram58 : Tree 12 := .close 6 0x843184214321421081322130
private theorem box12112_27_gram58_checked : box12112_27_gram58.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram54_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram58_run (by decide +kernel)

def box12112_27_gram54 : Tree 12 := .split 1 0x7683 2 3 (49328053552879) box12112_27_gram55 box12112_27_gram58
private theorem box12112_27_gram54_checked : box12112_27_gram54.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram53_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram54_run box12112_27_gram54_left_eq box12112_27_gram54_right_eq box12112_27_gram55_checked box12112_27_gram58_checked

private theorem box12112_27_gram59_run : box12112_27_gram53_right.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram53_right :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram53_right

private def box12112_27_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram53_right 0 0 2 3 (49328053552879) false).map Grid.toRows)
private def box12112_27_gram59_left : Option (Grid 12) := box12112_27_gram59_leftRows.map Grid.ofRows
private theorem box12112_27_gram59_left_eq : splitChild? row12112Orientation.signs box12112_27_gram53_right 0 0 2 3 (49328053552879) false = box12112_27_gram59_left := by decide +kernel

private def box12112_27_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram53_right 0 0 2 3 (49328053552879) true).map Grid.toRows)
private def box12112_27_gram59_right : Option (Grid 12) := box12112_27_gram59_rightRows.map Grid.ofRows
private theorem box12112_27_gram59_right_eq : splitChild? row12112Orientation.signs box12112_27_gram53_right 0 0 2 3 (49328053552879) true = box12112_27_gram59_right := by decide +kernel

private def box12112_27_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram59_left.bind (run row12112Orientation.signs 16 0x8431842143212180429892838132218093868163863261326130865265322130))).map Grid.toRows)
private def box12112_27_gram60_run0 : Option (Grid 12) := box12112_27_gram60_run0Rows.map Grid.ofRows
private theorem box12112_27_gram60_run0_eq : (box12112_27_gram59_left.bind (run row12112Orientation.signs 16 0x8431842143212180429892838132218093868163863261326130865265322130)) = box12112_27_gram60_run0 := by decide +kernel

private theorem box12112_27_gram60_run : box12112_27_gram59_left.bind (run row12112Orientation.signs 16 0x8431842143212180429892838132218093868163863261326130865265322130) = box12112_27_gram60_run0 :=
  box12112_27_gram60_run0_eq

def box12112_27_gram60 : Tree 12 := .close 16 0x8431842143212180429892838132218093868163863261326130865265322130
private theorem box12112_27_gram60_checked : box12112_27_gram60.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram59_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram60_run (by decide +kernel)

private def box12112_27_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram59_right.bind (run row12112Orientation.signs 6 0x843184214321421081322130))).map Grid.toRows)
private def box12112_27_gram61_run0 : Option (Grid 12) := box12112_27_gram61_run0Rows.map Grid.ofRows
private theorem box12112_27_gram61_run0_eq : (box12112_27_gram59_right.bind (run row12112Orientation.signs 6 0x843184214321421081322130)) = box12112_27_gram61_run0 := by decide +kernel

private theorem box12112_27_gram61_run : box12112_27_gram59_right.bind (run row12112Orientation.signs 6 0x843184214321421081322130) = box12112_27_gram61_run0 :=
  box12112_27_gram61_run0_eq

def box12112_27_gram61 : Tree 12 := .close 6 0x843184214321421081322130
private theorem box12112_27_gram61_checked : box12112_27_gram61.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram59_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram61_run (by decide +kernel)

def box12112_27_gram59 : Tree 12 := .split 0 0x0 2 3 (49328053552879) box12112_27_gram60 box12112_27_gram61
private theorem box12112_27_gram59_checked : box12112_27_gram59.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram53_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram59_run box12112_27_gram59_left_eq box12112_27_gram59_right_eq box12112_27_gram60_checked box12112_27_gram61_checked

def box12112_27_gram53 : Tree 12 := .split 1 0x4285 3 6 (-97237388637249) box12112_27_gram54 box12112_27_gram59
private theorem box12112_27_gram53_checked : box12112_27_gram53.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram25_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram53_run box12112_27_gram53_left_eq box12112_27_gram53_right_eq box12112_27_gram54_checked box12112_27_gram59_checked

def box12112_27_gram25 : Tree 12 := .split 0 0x0 2 8 (-70242604582639) box12112_27_gram26 box12112_27_gram53
private theorem box12112_27_gram25_checked : box12112_27_gram25.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram24_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram25_run box12112_27_gram25_left_eq box12112_27_gram25_right_eq box12112_27_gram26_checked box12112_27_gram53_checked

private def box12112_27_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram24_right.bind (run row12112Orientation.signs 11 0x21304210653232602130321086737263603221306320))).map Grid.toRows)
private def box12112_27_gram62_run0 : Option (Grid 12) := box12112_27_gram62_run0Rows.map Grid.ofRows
private theorem box12112_27_gram62_run0_eq : (box12112_27_gram24_right.bind (run row12112Orientation.signs 11 0x21304210653232602130321086737263603221306320)) = box12112_27_gram62_run0 := by decide +kernel

private theorem box12112_27_gram62_run : box12112_27_gram24_right.bind (run row12112Orientation.signs 11 0x21304210653232602130321086737263603221306320) = box12112_27_gram62_run0 :=
  box12112_27_gram62_run0_eq

private def box12112_27_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram62_run0 0 0 2 8 (-70242604582639) false).map Grid.toRows)
private def box12112_27_gram62_left : Option (Grid 12) := box12112_27_gram62_leftRows.map Grid.ofRows
private theorem box12112_27_gram62_left_eq : splitChild? row12112Orientation.signs box12112_27_gram62_run0 0 0 2 8 (-70242604582639) false = box12112_27_gram62_left := by decide +kernel

private def box12112_27_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram62_run0 0 0 2 8 (-70242604582639) true).map Grid.toRows)
private def box12112_27_gram62_right : Option (Grid 12) := box12112_27_gram62_rightRows.map Grid.ofRows
private theorem box12112_27_gram62_right_eq : splitChild? row12112Orientation.signs box12112_27_gram62_run0 0 0 2 8 (-70242604582639) true = box12112_27_gram62_right := by decide +kernel

private def box12112_27_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram62_left.bind (run row12112Orientation.signs 2 0x72838632))).map Grid.toRows)
private def box12112_27_gram63_run0 : Option (Grid 12) := box12112_27_gram63_run0Rows.map Grid.ofRows
private theorem box12112_27_gram63_run0_eq : (box12112_27_gram62_left.bind (run row12112Orientation.signs 2 0x72838632)) = box12112_27_gram63_run0 := by decide +kernel

private theorem box12112_27_gram63_run : box12112_27_gram62_left.bind (run row12112Orientation.signs 2 0x72838632) = box12112_27_gram63_run0 :=
  box12112_27_gram63_run0_eq

private def box12112_27_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram63_run0 0 0 2 8 (-91248864504856) false).map Grid.toRows)
private def box12112_27_gram63_left : Option (Grid 12) := box12112_27_gram63_leftRows.map Grid.ofRows
private theorem box12112_27_gram63_left_eq : splitChild? row12112Orientation.signs box12112_27_gram63_run0 0 0 2 8 (-91248864504856) false = box12112_27_gram63_left := by decide +kernel

private def box12112_27_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram63_run0 0 0 2 8 (-91248864504856) true).map Grid.toRows)
private def box12112_27_gram63_right : Option (Grid 12) := box12112_27_gram63_rightRows.map Grid.ofRows
private theorem box12112_27_gram63_right_eq : splitChild? row12112Orientation.signs box12112_27_gram63_run0 0 0 2 8 (-91248864504856) true = box12112_27_gram63_right := by decide +kernel

private def box12112_27_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram63_left.bind (run row12112Orientation.signs 9 0x729692869285956292717683728365828632))).map Grid.toRows)
private def box12112_27_gram64_run0 : Option (Grid 12) := box12112_27_gram64_run0Rows.map Grid.ofRows
private theorem box12112_27_gram64_run0_eq : (box12112_27_gram63_left.bind (run row12112Orientation.signs 9 0x729692869285956292717683728365828632)) = box12112_27_gram64_run0 := by decide +kernel

private theorem box12112_27_gram64_run : box12112_27_gram63_left.bind (run row12112Orientation.signs 9 0x729692869285956292717683728365828632) = box12112_27_gram64_run0 :=
  box12112_27_gram64_run0_eq

def box12112_27_gram64 : Tree 12 := .close 9 0x729692869285956292717683728365828632
private theorem box12112_27_gram64_checked : box12112_27_gram64.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram63_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram64_run (by decide +kernel)

private def box12112_27_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram63_right.bind (run row12112Orientation.signs 1 0x9286))).map Grid.toRows)
private def box12112_27_gram65_run0 : Option (Grid 12) := box12112_27_gram65_run0Rows.map Grid.ofRows
private theorem box12112_27_gram65_run0_eq : (box12112_27_gram63_right.bind (run row12112Orientation.signs 1 0x9286)) = box12112_27_gram65_run0 := by decide +kernel

private theorem box12112_27_gram65_run : box12112_27_gram63_right.bind (run row12112Orientation.signs 1 0x9286) = box12112_27_gram65_run0 :=
  box12112_27_gram65_run0_eq

private def box12112_27_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram65_run0 0 0 2 3 (89139248463215) false).map Grid.toRows)
private def box12112_27_gram65_left : Option (Grid 12) := box12112_27_gram65_leftRows.map Grid.ofRows
private theorem box12112_27_gram65_left_eq : splitChild? row12112Orientation.signs box12112_27_gram65_run0 0 0 2 3 (89139248463215) false = box12112_27_gram65_left := by decide +kernel

private def box12112_27_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram65_run0 0 0 2 3 (89139248463215) true).map Grid.toRows)
private def box12112_27_gram65_right : Option (Grid 12) := box12112_27_gram65_rightRows.map Grid.ofRows
private theorem box12112_27_gram65_right_eq : splitChild? row12112Orientation.signs box12112_27_gram65_run0 0 0 2 3 (89139248463215) true = box12112_27_gram65_right := by decide +kernel

private def box12112_27_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram65_left.bind (run row12112Orientation.signs 9 0x829686328296927172837183918281322130))).map Grid.toRows)
private def box12112_27_gram66_run0 : Option (Grid 12) := box12112_27_gram66_run0Rows.map Grid.ofRows
private theorem box12112_27_gram66_run0_eq : (box12112_27_gram65_left.bind (run row12112Orientation.signs 9 0x829686328296927172837183918281322130)) = box12112_27_gram66_run0 := by decide +kernel

private theorem box12112_27_gram66_run : box12112_27_gram65_left.bind (run row12112Orientation.signs 9 0x829686328296927172837183918281322130) = box12112_27_gram66_run0 :=
  box12112_27_gram66_run0_eq

def box12112_27_gram66 : Tree 12 := .close 9 0x829686328296927172837183918281322130
private theorem box12112_27_gram66_checked : box12112_27_gram66.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram65_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram66_run (by decide +kernel)

private def box12112_27_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram65_right.bind (run row12112Orientation.signs 11 0x92769285768372837263956286326532927121306320))).map Grid.toRows)
private def box12112_27_gram67_run0 : Option (Grid 12) := box12112_27_gram67_run0Rows.map Grid.ofRows
private theorem box12112_27_gram67_run0_eq : (box12112_27_gram65_right.bind (run row12112Orientation.signs 11 0x92769285768372837263956286326532927121306320)) = box12112_27_gram67_run0 := by decide +kernel

private theorem box12112_27_gram67_run : box12112_27_gram65_right.bind (run row12112Orientation.signs 11 0x92769285768372837263956286326532927121306320) = box12112_27_gram67_run0 :=
  box12112_27_gram67_run0_eq

def box12112_27_gram67 : Tree 12 := .close 11 0x92769285768372837263956286326532927121306320
private theorem box12112_27_gram67_checked : box12112_27_gram67.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram65_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram67_run (by decide +kernel)

def box12112_27_gram65 : Tree 12 := .split 1 0x9286 2 3 (89139248463215) box12112_27_gram66 box12112_27_gram67
private theorem box12112_27_gram65_checked : box12112_27_gram65.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram63_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram65_run box12112_27_gram65_left_eq box12112_27_gram65_right_eq box12112_27_gram66_checked box12112_27_gram67_checked

def box12112_27_gram63 : Tree 12 := .split 2 0x72838632 2 8 (-91248864504856) box12112_27_gram64 box12112_27_gram65
private theorem box12112_27_gram63_checked : box12112_27_gram63.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram62_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram63_run box12112_27_gram63_left_eq box12112_27_gram63_right_eq box12112_27_gram64_checked box12112_27_gram65_checked

private def box12112_27_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram62_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_27_gram68_run0 : Option (Grid 12) := box12112_27_gram68_run0Rows.map Grid.ofRows
private theorem box12112_27_gram68_run0_eq : (box12112_27_gram62_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_27_gram68_run0 := by decide +kernel

private theorem box12112_27_gram68_run : box12112_27_gram62_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_27_gram68_run0 :=
  box12112_27_gram68_run0_eq

private def box12112_27_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram68_run0 0 0 2 8 (-49236344660422) false).map Grid.toRows)
private def box12112_27_gram68_left : Option (Grid 12) := box12112_27_gram68_leftRows.map Grid.ofRows
private theorem box12112_27_gram68_left_eq : splitChild? row12112Orientation.signs box12112_27_gram68_run0 0 0 2 8 (-49236344660422) false = box12112_27_gram68_left := by decide +kernel

private def box12112_27_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram68_run0 0 0 2 8 (-49236344660422) true).map Grid.toRows)
private def box12112_27_gram68_right : Option (Grid 12) := box12112_27_gram68_rightRows.map Grid.ofRows
private theorem box12112_27_gram68_right_eq : splitChild? row12112Orientation.signs box12112_27_gram68_run0 0 0 2 8 (-49236344660422) true = box12112_27_gram68_right := by decide +kernel

private theorem box12112_27_gram69_run : box12112_27_gram68_left.bind (run row12112Orientation.signs 0 0x0) = box12112_27_gram68_left :=
  run_from_zero row12112Orientation.signs 0 box12112_27_gram68_left

private def box12112_27_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram68_left 0 0 2 3 (89139248463215) false).map Grid.toRows)
private def box12112_27_gram69_left : Option (Grid 12) := box12112_27_gram69_leftRows.map Grid.ofRows
private theorem box12112_27_gram69_left_eq : splitChild? row12112Orientation.signs box12112_27_gram68_left 0 0 2 3 (89139248463215) false = box12112_27_gram69_left := by decide +kernel

private def box12112_27_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_27_gram68_left 0 0 2 3 (89139248463215) true).map Grid.toRows)
private def box12112_27_gram69_right : Option (Grid 12) := box12112_27_gram69_rightRows.map Grid.ofRows
private theorem box12112_27_gram69_right_eq : splitChild? row12112Orientation.signs box12112_27_gram68_left 0 0 2 3 (89139248463215) true = box12112_27_gram69_right := by decide +kernel

private def box12112_27_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram69_left.bind (run row12112Orientation.signs 11 0x84214280423042108453538281328032403143212130))).map Grid.toRows)
private def box12112_27_gram70_run0 : Option (Grid 12) := box12112_27_gram70_run0Rows.map Grid.ofRows
private theorem box12112_27_gram70_run0_eq : (box12112_27_gram69_left.bind (run row12112Orientation.signs 11 0x84214280423042108453538281328032403143212130)) = box12112_27_gram70_run0 := by decide +kernel

private theorem box12112_27_gram70_run : box12112_27_gram69_left.bind (run row12112Orientation.signs 11 0x84214280423042108453538281328032403143212130) = box12112_27_gram70_run0 :=
  box12112_27_gram70_run0_eq

def box12112_27_gram70 : Tree 12 := .close 11 0x84214280423042108453538281328032403143212130
private theorem box12112_27_gram70_checked : box12112_27_gram70.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram69_left = true :=
  Tree.checkToFrom_close_eq box12112_27_gram70_run (by decide +kernel)

private def box12112_27_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram69_right.bind (run row12112Orientation.signs 9 0x843184214321326042108132603221306320))).map Grid.toRows)
private def box12112_27_gram71_run0 : Option (Grid 12) := box12112_27_gram71_run0Rows.map Grid.ofRows
private theorem box12112_27_gram71_run0_eq : (box12112_27_gram69_right.bind (run row12112Orientation.signs 9 0x843184214321326042108132603221306320)) = box12112_27_gram71_run0 := by decide +kernel

private theorem box12112_27_gram71_run : box12112_27_gram69_right.bind (run row12112Orientation.signs 9 0x843184214321326042108132603221306320) = box12112_27_gram71_run0 :=
  box12112_27_gram71_run0_eq

def box12112_27_gram71 : Tree 12 := .close 9 0x843184214321326042108132603221306320
private theorem box12112_27_gram71_checked : box12112_27_gram71.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram69_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram71_run (by decide +kernel)

def box12112_27_gram69 : Tree 12 := .split 0 0x0 2 3 (89139248463215) box12112_27_gram70 box12112_27_gram71
private theorem box12112_27_gram69_checked : box12112_27_gram69.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram68_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram69_run box12112_27_gram69_left_eq box12112_27_gram69_right_eq box12112_27_gram70_checked box12112_27_gram71_checked

private def box12112_27_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_27_gram68_right.bind (run row12112Orientation.signs 8 0x80418431403184214321402142858132))).map Grid.toRows)
private def box12112_27_gram72_run0 : Option (Grid 12) := box12112_27_gram72_run0Rows.map Grid.ofRows
private theorem box12112_27_gram72_run0_eq : (box12112_27_gram68_right.bind (run row12112Orientation.signs 8 0x80418431403184214321402142858132)) = box12112_27_gram72_run0 := by decide +kernel

private theorem box12112_27_gram72_run : box12112_27_gram68_right.bind (run row12112Orientation.signs 8 0x80418431403184214321402142858132) = box12112_27_gram72_run0 :=
  box12112_27_gram72_run0_eq

def box12112_27_gram72 : Tree 12 := .close 8 0x80418431403184214321402142858132
private theorem box12112_27_gram72_checked : box12112_27_gram72.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram68_right = true :=
  Tree.checkToFrom_close_eq box12112_27_gram72_run (by decide +kernel)

def box12112_27_gram68 : Tree 12 := .split 1 0x4285 2 8 (-49236344660422) box12112_27_gram69 box12112_27_gram72
private theorem box12112_27_gram68_checked : box12112_27_gram68.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram62_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram68_run box12112_27_gram68_left_eq box12112_27_gram68_right_eq box12112_27_gram69_checked box12112_27_gram72_checked

def box12112_27_gram62 : Tree 12 := .split 11 0x21304210653232602130321086737263603221306320 2 8 (-70242604582639) box12112_27_gram63 box12112_27_gram68
private theorem box12112_27_gram62_checked : box12112_27_gram62.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram24_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram62_run box12112_27_gram62_left_eq box12112_27_gram62_right_eq box12112_27_gram63_checked box12112_27_gram68_checked

def box12112_27_gram24 : Tree 12 := .split 1 0x7263 2 3 (70426022367554) box12112_27_gram25 box12112_27_gram62
private theorem box12112_27_gram24_checked : box12112_27_gram24.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram20_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram24_run box12112_27_gram24_left_eq box12112_27_gram24_right_eq box12112_27_gram25_checked box12112_27_gram62_checked

def box12112_27_gram20 : Tree 12 := .split 0 0x0 3 6 (-120791032827466) box12112_27_gram21 box12112_27_gram24
private theorem box12112_27_gram20_checked : box12112_27_gram20.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram2_right = true :=
  Tree.checkToFrom_split_eq box12112_27_gram20_run box12112_27_gram20_left_eq box12112_27_gram20_right_eq box12112_27_gram21_checked box12112_27_gram24_checked

def box12112_27_gram2 : Tree 12 := .split 3 0x326060323260 2 8 (-112255124427073) box12112_27_gram3 box12112_27_gram20
theorem box12112_27_gram2_checked : box12112_27_gram2.checkToFrom row12112Orientation.signs (fun _ => false) box12112_27_gram1_left = true :=
  Tree.checkToFrom_split_eq box12112_27_gram2_run box12112_27_gram2_left_eq box12112_27_gram2_right_eq box12112_27_gram3_checked box12112_27_gram20_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
