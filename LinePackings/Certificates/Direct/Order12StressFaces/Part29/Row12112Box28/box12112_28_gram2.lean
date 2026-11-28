module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.Bounds

/-! # Gram checks for row 12112 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_28_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1_left.bind (run row12112Orientation.signs 3 0x326060323260))).map Grid.toRows)
private def box12112_28_gram2_run0 : Option (Grid 12) := box12112_28_gram2_run0Rows.map Grid.ofRows
private theorem box12112_28_gram2_run0_eq : (box12112_28_gram1_left.bind (run row12112Orientation.signs 3 0x326060323260)) = box12112_28_gram2_run0 := by decide +kernel

private theorem box12112_28_gram2_run : box12112_28_gram1_left.bind (run row12112Orientation.signs 3 0x326060323260) = box12112_28_gram2_run0 :=
  box12112_28_gram2_run0_eq

private def box12112_28_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram2_run0 0 0 2 8 (-111995024002963) false).map Grid.toRows)
private def box12112_28_gram2_left : Option (Grid 12) := box12112_28_gram2_leftRows.map Grid.ofRows
private theorem box12112_28_gram2_left_eq : splitChild? row12112Orientation.signs box12112_28_gram2_run0 0 0 2 8 (-111995024002963) false = box12112_28_gram2_left := by decide +kernel

private def box12112_28_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram2_run0 0 0 2 8 (-111995024002963) true).map Grid.toRows)
private def box12112_28_gram2_right : Option (Grid 12) := box12112_28_gram2_rightRows.map Grid.ofRows
private theorem box12112_28_gram2_right_eq : splitChild? row12112Orientation.signs box12112_28_gram2_run0 0 0 2 8 (-111995024002963) true = box12112_28_gram2_right := by decide +kernel

private def box12112_28_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram2_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_28_gram3_run0 : Option (Grid 12) := box12112_28_gram3_run0Rows.map Grid.ofRows
private theorem box12112_28_gram3_run0_eq : (box12112_28_gram2_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_28_gram3_run0 := by decide +kernel

private theorem box12112_28_gram3_run : box12112_28_gram2_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_28_gram3_run0 :=
  box12112_28_gram3_run0_eq

private def box12112_28_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram3_run0 0 0 3 6 (-120186121858959) false).map Grid.toRows)
private def box12112_28_gram3_left : Option (Grid 12) := box12112_28_gram3_leftRows.map Grid.ofRows
private theorem box12112_28_gram3_left_eq : splitChild? row12112Orientation.signs box12112_28_gram3_run0 0 0 3 6 (-120186121858959) false = box12112_28_gram3_left := by decide +kernel

private def box12112_28_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram3_run0 0 0 3 6 (-120186121858959) true).map Grid.toRows)
private def box12112_28_gram3_right : Option (Grid 12) := box12112_28_gram3_rightRows.map Grid.ofRows
private theorem box12112_28_gram3_right_eq : splitChild? row12112Orientation.signs box12112_28_gram3_run0 0 0 3 6 (-120186121858959) true = box12112_28_gram3_right := by decide +kernel

private def box12112_28_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram3_left.bind (run row12112Orientation.signs 7 0x639893b6b976b376768386738632))).map Grid.toRows)
private def box12112_28_gram4_run0 : Option (Grid 12) := box12112_28_gram4_run0Rows.map Grid.ofRows
private theorem box12112_28_gram4_run0_eq : (box12112_28_gram3_left.bind (run row12112Orientation.signs 7 0x639893b6b976b376768386738632)) = box12112_28_gram4_run0 := by decide +kernel

private theorem box12112_28_gram4_run : box12112_28_gram3_left.bind (run row12112Orientation.signs 7 0x639893b6b976b376768386738632) = box12112_28_gram4_run0 :=
  box12112_28_gram4_run0_eq

def box12112_28_gram4 : Tree 12 := .close 7 0x639893b6b976b376768386738632
private theorem box12112_28_gram4_checked : box12112_28_gram4.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram3_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram4_run (by decide +kernel)

private def box12112_28_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram3_right.bind (run row12112Orientation.signs 3 0x867372637063))).map Grid.toRows)
private def box12112_28_gram5_run0 : Option (Grid 12) := box12112_28_gram5_run0Rows.map Grid.ofRows
private theorem box12112_28_gram5_run0_eq : (box12112_28_gram3_right.bind (run row12112Orientation.signs 3 0x867372637063)) = box12112_28_gram5_run0 := by decide +kernel

private theorem box12112_28_gram5_run : box12112_28_gram3_right.bind (run row12112Orientation.signs 3 0x867372637063) = box12112_28_gram5_run0 :=
  box12112_28_gram5_run0_eq

private def box12112_28_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram5_run0 0 0 2 3 (70882982715365) false).map Grid.toRows)
private def box12112_28_gram5_left : Option (Grid 12) := box12112_28_gram5_leftRows.map Grid.ofRows
private theorem box12112_28_gram5_left_eq : splitChild? row12112Orientation.signs box12112_28_gram5_run0 0 0 2 3 (70882982715365) false = box12112_28_gram5_left := by decide +kernel

private def box12112_28_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram5_run0 0 0 2 3 (70882982715365) true).map Grid.toRows)
private def box12112_28_gram5_right : Option (Grid 12) := box12112_28_gram5_rightRows.map Grid.ofRows
private theorem box12112_28_gram5_right_eq : splitChild? row12112Orientation.signs box12112_28_gram5_run0 0 0 2 3 (70882982715365) true = box12112_28_gram5_right := by decide +kernel

private def box12112_28_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram5_left.bind (run row12112Orientation.signs 3 0x728382736532))).map Grid.toRows)
private def box12112_28_gram6_run0 : Option (Grid 12) := box12112_28_gram6_run0Rows.map Grid.ofRows
private theorem box12112_28_gram6_run0_eq : (box12112_28_gram5_left.bind (run row12112Orientation.signs 3 0x728382736532)) = box12112_28_gram6_run0 := by decide +kernel

private theorem box12112_28_gram6_run : box12112_28_gram5_left.bind (run row12112Orientation.signs 3 0x728382736532) = box12112_28_gram6_run0 :=
  box12112_28_gram6_run0_eq

private def box12112_28_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram6_run0 0 0 2 8 (-144867860354244) false).map Grid.toRows)
private def box12112_28_gram6_left : Option (Grid 12) := box12112_28_gram6_leftRows.map Grid.ofRows
private theorem box12112_28_gram6_left_eq : splitChild? row12112Orientation.signs box12112_28_gram6_run0 0 0 2 8 (-144867860354244) false = box12112_28_gram6_left := by decide +kernel

private def box12112_28_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram6_run0 0 0 2 8 (-144867860354244) true).map Grid.toRows)
private def box12112_28_gram6_right : Option (Grid 12) := box12112_28_gram6_rightRows.map Grid.ofRows
private theorem box12112_28_gram6_right_eq : splitChild? row12112Orientation.signs box12112_28_gram6_run0 0 0 2 8 (-144867860354244) true = box12112_28_gram6_right := by decide +kernel

private def box12112_28_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram6_left.bind (run row12112Orientation.signs 10 0x6398867363989365958293729286928565828632))).map Grid.toRows)
private def box12112_28_gram7_run0 : Option (Grid 12) := box12112_28_gram7_run0Rows.map Grid.ofRows
private theorem box12112_28_gram7_run0_eq : (box12112_28_gram6_left.bind (run row12112Orientation.signs 10 0x6398867363989365958293729286928565828632)) = box12112_28_gram7_run0 := by decide +kernel

private theorem box12112_28_gram7_run : box12112_28_gram6_left.bind (run row12112Orientation.signs 10 0x6398867363989365958293729286928565828632) = box12112_28_gram7_run0 :=
  box12112_28_gram7_run0_eq

def box12112_28_gram7 : Tree 12 := .close 10 0x6398867363989365958293729286928565828632
private theorem box12112_28_gram7_checked : box12112_28_gram7.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram6_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram7_run (by decide +kernel)

private theorem box12112_28_gram8_run : box12112_28_gram6_right.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram6_right :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram6_right

private def box12112_28_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram6_right 0 0 3 6 (-96662491455531) false).map Grid.toRows)
private def box12112_28_gram8_left : Option (Grid 12) := box12112_28_gram8_leftRows.map Grid.ofRows
private theorem box12112_28_gram8_left_eq : splitChild? row12112Orientation.signs box12112_28_gram6_right 0 0 3 6 (-96662491455531) false = box12112_28_gram8_left := by decide +kernel

private def box12112_28_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram6_right 0 0 3 6 (-96662491455531) true).map Grid.toRows)
private def box12112_28_gram8_right : Option (Grid 12) := box12112_28_gram8_rightRows.map Grid.ofRows
private theorem box12112_28_gram8_right_eq : splitChild? row12112Orientation.signs box12112_28_gram6_right 0 0 3 6 (-96662491455531) true = box12112_28_gram8_right := by decide +kernel

private def box12112_28_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram8_left.bind (run row12112Orientation.signs 8 0x63989365958265829372928686738632))).map Grid.toRows)
private def box12112_28_gram9_run0 : Option (Grid 12) := box12112_28_gram9_run0Rows.map Grid.ofRows
private theorem box12112_28_gram9_run0_eq : (box12112_28_gram8_left.bind (run row12112Orientation.signs 8 0x63989365958265829372928686738632)) = box12112_28_gram9_run0 := by decide +kernel

private theorem box12112_28_gram9_run : box12112_28_gram8_left.bind (run row12112Orientation.signs 8 0x63989365958265829372928686738632) = box12112_28_gram9_run0 :=
  box12112_28_gram9_run0_eq

def box12112_28_gram9 : Tree 12 := .close 8 0x63989365958265829372928686738632
private theorem box12112_28_gram9_checked : box12112_28_gram9.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram8_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram9_run (by decide +kernel)

private def box12112_28_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram8_right.bind (run row12112Orientation.signs 1 0x8673))).map Grid.toRows)
private def box12112_28_gram10_run0 : Option (Grid 12) := box12112_28_gram10_run0Rows.map Grid.ofRows
private theorem box12112_28_gram10_run0_eq : (box12112_28_gram8_right.bind (run row12112Orientation.signs 1 0x8673)) = box12112_28_gram10_run0 := by decide +kernel

private theorem box12112_28_gram10_run : box12112_28_gram8_right.bind (run row12112Orientation.signs 1 0x8673) = box12112_28_gram10_run0 :=
  box12112_28_gram10_run0_eq

private def box12112_28_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram10_run0 0 0 2 3 (49830672487037) false).map Grid.toRows)
private def box12112_28_gram10_left : Option (Grid 12) := box12112_28_gram10_leftRows.map Grid.ofRows
private theorem box12112_28_gram10_left_eq : splitChild? row12112Orientation.signs box12112_28_gram10_run0 0 0 2 3 (49830672487037) false = box12112_28_gram10_left := by decide +kernel

private def box12112_28_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram10_run0 0 0 2 3 (49830672487037) true).map Grid.toRows)
private def box12112_28_gram10_right : Option (Grid 12) := box12112_28_gram10_rightRows.map Grid.ofRows
private theorem box12112_28_gram10_right_eq : splitChild? row12112Orientation.signs box12112_28_gram10_run0 0 0 2 3 (49830672487037) true = box12112_28_gram10_right := by decide +kernel

private def box12112_28_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram10_left.bind (run row12112Orientation.signs 5 0x92716130728360322130))).map Grid.toRows)
private def box12112_28_gram11_run0 : Option (Grid 12) := box12112_28_gram11_run0Rows.map Grid.ofRows
private theorem box12112_28_gram11_run0_eq : (box12112_28_gram10_left.bind (run row12112Orientation.signs 5 0x92716130728360322130)) = box12112_28_gram11_run0 := by decide +kernel

private theorem box12112_28_gram11_run : box12112_28_gram10_left.bind (run row12112Orientation.signs 5 0x92716130728360322130) = box12112_28_gram11_run0 :=
  box12112_28_gram11_run0_eq

private def box12112_28_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram11_run0 0 0 2 8 (-128431442178604) false).map Grid.toRows)
private def box12112_28_gram11_left : Option (Grid 12) := box12112_28_gram11_leftRows.map Grid.ofRows
private theorem box12112_28_gram11_left_eq : splitChild? row12112Orientation.signs box12112_28_gram11_run0 0 0 2 8 (-128431442178604) false = box12112_28_gram11_left := by decide +kernel

private def box12112_28_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram11_run0 0 0 2 8 (-128431442178604) true).map Grid.toRows)
private def box12112_28_gram11_right : Option (Grid 12) := box12112_28_gram11_rightRows.map Grid.ofRows
private theorem box12112_28_gram11_right_eq : splitChild? row12112Orientation.signs box12112_28_gram11_run0 0 0 2 8 (-128431442178604) true = box12112_28_gram11_right := by decide +kernel

private def box12112_28_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram11_left.bind (run row12112Orientation.signs 23 0x63959365659365838673956365326398539693658673958292716398927693659582917292867683728365828632))).map Grid.toRows)
private def box12112_28_gram12_run0 : Option (Grid 12) := box12112_28_gram12_run0Rows.map Grid.ofRows
private theorem box12112_28_gram12_run0_eq : (box12112_28_gram11_left.bind (run row12112Orientation.signs 23 0x63959365659365838673956365326398539693658673958292716398927693659582917292867683728365828632)) = box12112_28_gram12_run0 := by decide +kernel

private theorem box12112_28_gram12_run : box12112_28_gram11_left.bind (run row12112Orientation.signs 23 0x63959365659365838673956365326398539693658673958292716398927693659582917292867683728365828632) = box12112_28_gram12_run0 :=
  box12112_28_gram12_run0_eq

def box12112_28_gram12 : Tree 12 := .close 23 0x63959365659365838673956365326398539693658673958292716398927693659582917292867683728365828632
private theorem box12112_28_gram12_checked : box12112_28_gram12.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram11_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram12_run (by decide +kernel)

private def box12112_28_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram11_right.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_28_gram13_run0 : Option (Grid 12) := box12112_28_gram13_run0Rows.map Grid.ofRows
private theorem box12112_28_gram13_run0_eq : (box12112_28_gram11_right.bind (run row12112Orientation.signs 1 0x7283)) = box12112_28_gram13_run0 := by decide +kernel

private theorem box12112_28_gram13_run : box12112_28_gram11_right.bind (run row12112Orientation.signs 1 0x7283) = box12112_28_gram13_run0 :=
  box12112_28_gram13_run0_eq

private def box12112_28_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram13_run0 0 0 3 6 (-84900676253817) false).map Grid.toRows)
private def box12112_28_gram13_left : Option (Grid 12) := box12112_28_gram13_leftRows.map Grid.ofRows
private theorem box12112_28_gram13_left_eq : splitChild? row12112Orientation.signs box12112_28_gram13_run0 0 0 3 6 (-84900676253817) false = box12112_28_gram13_left := by decide +kernel

private def box12112_28_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram13_run0 0 0 3 6 (-84900676253817) true).map Grid.toRows)
private def box12112_28_gram13_right : Option (Grid 12) := box12112_28_gram13_rightRows.map Grid.ofRows
private theorem box12112_28_gram13_right_eq : splitChild? row12112Orientation.signs box12112_28_gram13_run0 0 0 3 6 (-84900676253817) true = box12112_28_gram13_right := by decide +kernel

private def box12112_28_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram13_left.bind (run row12112Orientation.signs 17 0x91639382917271326132927121306398729832989276936595829286768386326532))).map Grid.toRows)
private def box12112_28_gram14_run0 : Option (Grid 12) := box12112_28_gram14_run0Rows.map Grid.ofRows
private theorem box12112_28_gram14_run0_eq : (box12112_28_gram13_left.bind (run row12112Orientation.signs 17 0x91639382917271326132927121306398729832989276936595829286768386326532)) = box12112_28_gram14_run0 := by decide +kernel

private theorem box12112_28_gram14_run : box12112_28_gram13_left.bind (run row12112Orientation.signs 17 0x91639382917271326132927121306398729832989276936595829286768386326532) = box12112_28_gram14_run0 :=
  box12112_28_gram14_run0_eq

def box12112_28_gram14 : Tree 12 := .close 17 0x91639382917271326132927121306398729832989276936595829286768386326532
private theorem box12112_28_gram14_checked : box12112_28_gram14.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram13_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram14_run (by decide +kernel)

private def box12112_28_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram13_right.bind (run row12112Orientation.signs 5 0x93659582928665828632))).map Grid.toRows)
private def box12112_28_gram15_run0 : Option (Grid 12) := box12112_28_gram15_run0Rows.map Grid.ofRows
private theorem box12112_28_gram15_run0_eq : (box12112_28_gram13_right.bind (run row12112Orientation.signs 5 0x93659582928665828632)) = box12112_28_gram15_run0 := by decide +kernel

private theorem box12112_28_gram15_run : box12112_28_gram13_right.bind (run row12112Orientation.signs 5 0x93659582928665828632) = box12112_28_gram15_run0 :=
  box12112_28_gram15_run0_eq

private def box12112_28_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram15_run0 0 0 2 3 (39304517372873) false).map Grid.toRows)
private def box12112_28_gram15_left : Option (Grid 12) := box12112_28_gram15_leftRows.map Grid.ofRows
private theorem box12112_28_gram15_left_eq : splitChild? row12112Orientation.signs box12112_28_gram15_run0 0 0 2 3 (39304517372873) false = box12112_28_gram15_left := by decide +kernel

private def box12112_28_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram15_run0 0 0 2 3 (39304517372873) true).map Grid.toRows)
private def box12112_28_gram15_right : Option (Grid 12) := box12112_28_gram15_rightRows.map Grid.ofRows
private theorem box12112_28_gram15_right_eq : splitChild? row12112Orientation.signs box12112_28_gram15_run0 0 0 2 3 (39304517372873) true = box12112_28_gram15_right := by decide +kernel

private def box12112_28_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram15_left.bind (run row12112Orientation.signs 7 0x9276928576839563658253828632))).map Grid.toRows)
private def box12112_28_gram16_run0 : Option (Grid 12) := box12112_28_gram16_run0Rows.map Grid.ofRows
private theorem box12112_28_gram16_run0_eq : (box12112_28_gram15_left.bind (run row12112Orientation.signs 7 0x9276928576839563658253828632)) = box12112_28_gram16_run0 := by decide +kernel

private theorem box12112_28_gram16_run : box12112_28_gram15_left.bind (run row12112Orientation.signs 7 0x9276928576839563658253828632) = box12112_28_gram16_run0 :=
  box12112_28_gram16_run0_eq

def box12112_28_gram16 : Tree 12 := .close 7 0x9276928576839563658253828632
private theorem box12112_28_gram16_checked : box12112_28_gram16.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram15_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram16_run (by decide +kernel)

private def box12112_28_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram15_right.bind (run row12112Orientation.signs 9 0x329693869276768392839362863292712130))).map Grid.toRows)
private def box12112_28_gram17_run0 : Option (Grid 12) := box12112_28_gram17_run0Rows.map Grid.ofRows
private theorem box12112_28_gram17_run0_eq : (box12112_28_gram15_right.bind (run row12112Orientation.signs 9 0x329693869276768392839362863292712130)) = box12112_28_gram17_run0 := by decide +kernel

private theorem box12112_28_gram17_run : box12112_28_gram15_right.bind (run row12112Orientation.signs 9 0x329693869276768392839362863292712130) = box12112_28_gram17_run0 :=
  box12112_28_gram17_run0_eq

def box12112_28_gram17 : Tree 12 := .close 9 0x329693869276768392839362863292712130
private theorem box12112_28_gram17_checked : box12112_28_gram17.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram15_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram17_run (by decide +kernel)

def box12112_28_gram15 : Tree 12 := .split 5 0x93659582928665828632 2 3 (39304517372873) box12112_28_gram16 box12112_28_gram17
private theorem box12112_28_gram15_checked : box12112_28_gram15.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram13_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram15_run box12112_28_gram15_left_eq box12112_28_gram15_right_eq box12112_28_gram16_checked box12112_28_gram17_checked

def box12112_28_gram13 : Tree 12 := .split 1 0x7283 3 6 (-84900676253817) box12112_28_gram14 box12112_28_gram15
private theorem box12112_28_gram13_checked : box12112_28_gram13.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram11_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram13_run box12112_28_gram13_left_eq box12112_28_gram13_right_eq box12112_28_gram14_checked box12112_28_gram15_checked

def box12112_28_gram11 : Tree 12 := .split 5 0x92716130728360322130 2 8 (-128431442178604) box12112_28_gram12 box12112_28_gram13
private theorem box12112_28_gram11_checked : box12112_28_gram11.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram10_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram11_run box12112_28_gram11_left_eq box12112_28_gram11_right_eq box12112_28_gram12_checked box12112_28_gram13_checked

private def box12112_28_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram10_right.bind (run row12112Orientation.signs 15 0x928595636592958295629362927172969286768372838632653292712130))).map Grid.toRows)
private def box12112_28_gram18_run0 : Option (Grid 12) := box12112_28_gram18_run0Rows.map Grid.ofRows
private theorem box12112_28_gram18_run0_eq : (box12112_28_gram10_right.bind (run row12112Orientation.signs 15 0x928595636592958295629362927172969286768372838632653292712130)) = box12112_28_gram18_run0 := by decide +kernel

private theorem box12112_28_gram18_run : box12112_28_gram10_right.bind (run row12112Orientation.signs 15 0x928595636592958295629362927172969286768372838632653292712130) = box12112_28_gram18_run0 :=
  box12112_28_gram18_run0_eq

def box12112_28_gram18 : Tree 12 := .close 15 0x928595636592958295629362927172969286768372838632653292712130
private theorem box12112_28_gram18_checked : box12112_28_gram18.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram10_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram18_run (by decide +kernel)

def box12112_28_gram10 : Tree 12 := .split 1 0x8673 2 3 (49830672487037) box12112_28_gram11 box12112_28_gram18
private theorem box12112_28_gram10_checked : box12112_28_gram10.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram8_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram10_run box12112_28_gram10_left_eq box12112_28_gram10_right_eq box12112_28_gram11_checked box12112_28_gram18_checked

def box12112_28_gram8 : Tree 12 := .split 0 0x0 3 6 (-96662491455531) box12112_28_gram9 box12112_28_gram10
private theorem box12112_28_gram8_checked : box12112_28_gram8.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram6_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram8_run box12112_28_gram8_left_eq box12112_28_gram8_right_eq box12112_28_gram9_checked box12112_28_gram10_checked

def box12112_28_gram6 : Tree 12 := .split 3 0x728382736532 2 8 (-144867860354244) box12112_28_gram7 box12112_28_gram8
private theorem box12112_28_gram6_checked : box12112_28_gram6.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram5_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram6_run box12112_28_gram6_left_eq box12112_28_gram6_right_eq box12112_28_gram7_checked box12112_28_gram8_checked

private def box12112_28_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram5_right.bind (run row12112Orientation.signs 10 0x7296927676837283726386329271723021306320))).map Grid.toRows)
private def box12112_28_gram19_run0 : Option (Grid 12) := box12112_28_gram19_run0Rows.map Grid.ofRows
private theorem box12112_28_gram19_run0_eq : (box12112_28_gram5_right.bind (run row12112Orientation.signs 10 0x7296927676837283726386329271723021306320)) = box12112_28_gram19_run0 := by decide +kernel

private theorem box12112_28_gram19_run : box12112_28_gram5_right.bind (run row12112Orientation.signs 10 0x7296927676837283726386329271723021306320) = box12112_28_gram19_run0 :=
  box12112_28_gram19_run0_eq

def box12112_28_gram19 : Tree 12 := .close 10 0x7296927676837283726386329271723021306320
private theorem box12112_28_gram19_checked : box12112_28_gram19.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram5_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram19_run (by decide +kernel)

def box12112_28_gram5 : Tree 12 := .split 3 0x867372637063 2 3 (70882982715365) box12112_28_gram6 box12112_28_gram19
private theorem box12112_28_gram5_checked : box12112_28_gram5.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram3_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram5_run box12112_28_gram5_left_eq box12112_28_gram5_right_eq box12112_28_gram6_checked box12112_28_gram19_checked

def box12112_28_gram3 : Tree 12 := .split 1 0x7283 3 6 (-120186121858959) box12112_28_gram4 box12112_28_gram5
private theorem box12112_28_gram3_checked : box12112_28_gram3.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram2_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram3_run box12112_28_gram3_left_eq box12112_28_gram3_right_eq box12112_28_gram4_checked box12112_28_gram5_checked

private theorem box12112_28_gram20_run : box12112_28_gram2_right.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram2_right :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram2_right

private def box12112_28_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram2_right 0 0 3 6 (-120186121858959) false).map Grid.toRows)
private def box12112_28_gram20_left : Option (Grid 12) := box12112_28_gram20_leftRows.map Grid.ofRows
private theorem box12112_28_gram20_left_eq : splitChild? row12112Orientation.signs box12112_28_gram2_right 0 0 3 6 (-120186121858959) false = box12112_28_gram20_left := by decide +kernel

private def box12112_28_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram2_right 0 0 3 6 (-120186121858959) true).map Grid.toRows)
private def box12112_28_gram20_right : Option (Grid 12) := box12112_28_gram20_rightRows.map Grid.ofRows
private theorem box12112_28_gram20_right_eq : splitChild? row12112Orientation.signs box12112_28_gram2_right 0 0 3 6 (-120186121858959) true = box12112_28_gram20_right := by decide +kernel

private def box12112_28_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram20_left.bind (run row12112Orientation.signs 20 0xb376a2b57683b873b5628630213092b6b376768365326032326086306032326086736173b2636032))).map Grid.toRows)
private def box12112_28_gram21_run0 : Option (Grid 12) := box12112_28_gram21_run0Rows.map Grid.ofRows
private theorem box12112_28_gram21_run0_eq : (box12112_28_gram20_left.bind (run row12112Orientation.signs 20 0xb376a2b57683b873b5628630213092b6b376768365326032326086306032326086736173b2636032)) = box12112_28_gram21_run0 := by decide +kernel

private theorem box12112_28_gram21_run : box12112_28_gram20_left.bind (run row12112Orientation.signs 20 0xb376a2b57683b873b5628630213092b6b376768365326032326086306032326086736173b2636032) = box12112_28_gram21_run0 :=
  box12112_28_gram21_run0_eq

private def box12112_28_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram21_run0 0 0 2 8 (-70386693130837) false).map Grid.toRows)
private def box12112_28_gram21_left : Option (Grid 12) := box12112_28_gram21_leftRows.map Grid.ofRows
private theorem box12112_28_gram21_left_eq : splitChild? row12112Orientation.signs box12112_28_gram21_run0 0 0 2 8 (-70386693130837) false = box12112_28_gram21_left := by decide +kernel

private def box12112_28_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram21_run0 0 0 2 8 (-70386693130837) true).map Grid.toRows)
private def box12112_28_gram21_right : Option (Grid 12) := box12112_28_gram21_rightRows.map Grid.ofRows
private theorem box12112_28_gram21_right_eq : splitChild? row12112Orientation.signs box12112_28_gram21_run0 0 0 2 8 (-70386693130837) true = box12112_28_gram21_right := by decide +kernel

private def box12112_28_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram21_left.bind (run row12112Orientation.signs 7 0x6398936292868673639893768632))).map Grid.toRows)
private def box12112_28_gram22_run0 : Option (Grid 12) := box12112_28_gram22_run0Rows.map Grid.ofRows
private theorem box12112_28_gram22_run0_eq : (box12112_28_gram21_left.bind (run row12112Orientation.signs 7 0x6398936292868673639893768632)) = box12112_28_gram22_run0 := by decide +kernel

private theorem box12112_28_gram22_run : box12112_28_gram21_left.bind (run row12112Orientation.signs 7 0x6398936292868673639893768632) = box12112_28_gram22_run0 :=
  box12112_28_gram22_run0_eq

def box12112_28_gram22 : Tree 12 := .close 7 0x6398936292868673639893768632
private theorem box12112_28_gram22_checked : box12112_28_gram22.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram21_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram22_run (by decide +kernel)

private def box12112_28_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram21_right.bind (run row12112Orientation.signs 31 0x84324281843143214310421040812180813080738163865281706130639893b6b98565b38673706384a295826398b38793b692b6b98542859582b852a852))).map Grid.toRows)
private def box12112_28_gram23_run0 : Option (Grid 12) := box12112_28_gram23_run0Rows.map Grid.ofRows
private theorem box12112_28_gram23_run0_eq : (box12112_28_gram21_right.bind (run row12112Orientation.signs 31 0x84324281843143214310421040812180813080738163865281706130639893b6b98565b38673706384a295826398b38793b692b6b98542859582b852a852)) = box12112_28_gram23_run0 := by decide +kernel

private theorem box12112_28_gram23_run : box12112_28_gram21_right.bind (run row12112Orientation.signs 31 0x84324281843143214310421040812180813080738163865281706130639893b6b98565b38673706384a295826398b38793b692b6b98542859582b852a852) = box12112_28_gram23_run0 :=
  box12112_28_gram23_run0_eq

def box12112_28_gram23 : Tree 12 := .close 31 0x84324281843143214310421040812180813080738163865281706130639893b6b98565b38673706384a295826398b38793b692b6b98542859582b852a852
private theorem box12112_28_gram23_checked : box12112_28_gram23.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram21_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram23_run (by decide +kernel)

def box12112_28_gram21 : Tree 12 := .split 20 0xb376a2b57683b873b5628630213092b6b376768365326032326086306032326086736173b2636032 2 8 (-70386693130837) box12112_28_gram22 box12112_28_gram23
private theorem box12112_28_gram21_checked : box12112_28_gram21.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram20_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram21_run box12112_28_gram21_left_eq box12112_28_gram21_right_eq box12112_28_gram22_checked box12112_28_gram23_checked

private def box12112_28_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram20_right.bind (run row12112Orientation.signs 1 0x7263))).map Grid.toRows)
private def box12112_28_gram24_run0 : Option (Grid 12) := box12112_28_gram24_run0Rows.map Grid.ofRows
private theorem box12112_28_gram24_run0_eq : (box12112_28_gram20_right.bind (run row12112Orientation.signs 1 0x7263)) = box12112_28_gram24_run0 := by decide +kernel

private theorem box12112_28_gram24_run : box12112_28_gram20_right.bind (run row12112Orientation.signs 1 0x7263) = box12112_28_gram24_run0 :=
  box12112_28_gram24_run0_eq

private def box12112_28_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram24_run0 0 0 2 3 (70882982715365) false).map Grid.toRows)
private def box12112_28_gram24_left : Option (Grid 12) := box12112_28_gram24_leftRows.map Grid.ofRows
private theorem box12112_28_gram24_left_eq : splitChild? row12112Orientation.signs box12112_28_gram24_run0 0 0 2 3 (70882982715365) false = box12112_28_gram24_left := by decide +kernel

private def box12112_28_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram24_run0 0 0 2 3 (70882982715365) true).map Grid.toRows)
private def box12112_28_gram24_right : Option (Grid 12) := box12112_28_gram24_rightRows.map Grid.ofRows
private theorem box12112_28_gram24_right_eq : splitChild? row12112Orientation.signs box12112_28_gram24_run0 0 0 2 3 (70882982715365) true = box12112_28_gram24_right := by decide +kernel

private theorem box12112_28_gram25_run : box12112_28_gram24_left.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram24_left :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram24_left

private def box12112_28_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram24_left 0 0 2 8 (-70386693130837) false).map Grid.toRows)
private def box12112_28_gram25_left : Option (Grid 12) := box12112_28_gram25_leftRows.map Grid.ofRows
private theorem box12112_28_gram25_left_eq : splitChild? row12112Orientation.signs box12112_28_gram24_left 0 0 2 8 (-70386693130837) false = box12112_28_gram25_left := by decide +kernel

private def box12112_28_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram24_left 0 0 2 8 (-70386693130837) true).map Grid.toRows)
private def box12112_28_gram25_right : Option (Grid 12) := box12112_28_gram25_rightRows.map Grid.ofRows
private theorem box12112_28_gram25_right_eq : splitChild? row12112Orientation.signs box12112_28_gram24_left 0 0 2 8 (-70386693130837) true = box12112_28_gram25_right := by decide +kernel

private theorem box12112_28_gram26_run : box12112_28_gram25_left.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram25_left :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram25_left

private def box12112_28_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram25_left 0 0 3 6 (-96662491455531) false).map Grid.toRows)
private def box12112_28_gram26_left : Option (Grid 12) := box12112_28_gram26_leftRows.map Grid.ofRows
private theorem box12112_28_gram26_left_eq : splitChild? row12112Orientation.signs box12112_28_gram25_left 0 0 3 6 (-96662491455531) false = box12112_28_gram26_left := by decide +kernel

private def box12112_28_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram25_left 0 0 3 6 (-96662491455531) true).map Grid.toRows)
private def box12112_28_gram26_right : Option (Grid 12) := box12112_28_gram26_rightRows.map Grid.ofRows
private theorem box12112_28_gram26_right_eq : splitChild? row12112Orientation.signs box12112_28_gram25_left 0 0 3 6 (-96662491455531) true = box12112_28_gram26_right := by decide +kernel

private def box12112_28_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram26_left.bind (run row12112Orientation.signs 2 0x86736173))).map Grid.toRows)
private def box12112_28_gram27_run0 : Option (Grid 12) := box12112_28_gram27_run0Rows.map Grid.ofRows
private theorem box12112_28_gram27_run0_eq : (box12112_28_gram26_left.bind (run row12112Orientation.signs 2 0x86736173)) = box12112_28_gram27_run0 := by decide +kernel

private theorem box12112_28_gram27_run : box12112_28_gram26_left.bind (run row12112Orientation.signs 2 0x86736173) = box12112_28_gram27_run0 :=
  box12112_28_gram27_run0_eq

private def box12112_28_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram27_run0 0 0 2 3 (49830672487037) false).map Grid.toRows)
private def box12112_28_gram27_left : Option (Grid 12) := box12112_28_gram27_leftRows.map Grid.ofRows
private theorem box12112_28_gram27_left_eq : splitChild? row12112Orientation.signs box12112_28_gram27_run0 0 0 2 3 (49830672487037) false = box12112_28_gram27_left := by decide +kernel

private def box12112_28_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram27_run0 0 0 2 3 (49830672487037) true).map Grid.toRows)
private def box12112_28_gram27_right : Option (Grid 12) := box12112_28_gram27_rightRows.map Grid.ofRows
private theorem box12112_28_gram27_right_eq : splitChild? row12112Orientation.signs box12112_28_gram27_run0 0 0 2 3 (49830672487037) true = box12112_28_gram27_right := by decide +kernel

private def box12112_28_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram27_left.bind (run row12112Orientation.signs 3 0x613060322130))).map Grid.toRows)
private def box12112_28_gram28_run0 : Option (Grid 12) := box12112_28_gram28_run0Rows.map Grid.ofRows
private theorem box12112_28_gram28_run0_eq : (box12112_28_gram27_left.bind (run row12112Orientation.signs 3 0x613060322130)) = box12112_28_gram28_run0 := by decide +kernel

private theorem box12112_28_gram28_run : box12112_28_gram27_left.bind (run row12112Orientation.signs 3 0x613060322130) = box12112_28_gram28_run0 :=
  box12112_28_gram28_run0_eq

private def box12112_28_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram28_run0 0 0 2 8 (-91190858566900) false).map Grid.toRows)
private def box12112_28_gram28_left : Option (Grid 12) := box12112_28_gram28_leftRows.map Grid.ofRows
private theorem box12112_28_gram28_left_eq : splitChild? row12112Orientation.signs box12112_28_gram28_run0 0 0 2 8 (-91190858566900) false = box12112_28_gram28_left := by decide +kernel

private def box12112_28_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram28_run0 0 0 2 8 (-91190858566900) true).map Grid.toRows)
private def box12112_28_gram28_right : Option (Grid 12) := box12112_28_gram28_rightRows.map Grid.ofRows
private theorem box12112_28_gram28_right_eq : splitChild? row12112Orientation.signs box12112_28_gram28_run0 0 0 2 8 (-91190858566900) true = box12112_28_gram28_right := by decide +kernel

private def box12112_28_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram28_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_28_gram29_run0 : Option (Grid 12) := box12112_28_gram29_run0Rows.map Grid.ofRows
private theorem box12112_28_gram29_run0_eq : (box12112_28_gram28_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_28_gram29_run0 := by decide +kernel

private theorem box12112_28_gram29_run : box12112_28_gram28_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_28_gram29_run0 :=
  box12112_28_gram29_run0_eq

private def box12112_28_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram29_run0 0 0 3 6 (-108424306657245) false).map Grid.toRows)
private def box12112_28_gram29_left : Option (Grid 12) := box12112_28_gram29_leftRows.map Grid.ofRows
private theorem box12112_28_gram29_left_eq : splitChild? row12112Orientation.signs box12112_28_gram29_run0 0 0 3 6 (-108424306657245) false = box12112_28_gram29_left := by decide +kernel

private def box12112_28_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram29_run0 0 0 3 6 (-108424306657245) true).map Grid.toRows)
private def box12112_28_gram29_right : Option (Grid 12) := box12112_28_gram29_rightRows.map Grid.ofRows
private theorem box12112_28_gram29_right_eq : splitChild? row12112Orientation.signs box12112_28_gram29_run0 0 0 3 6 (-108424306657245) true = box12112_28_gram29_right := by decide +kernel

private def box12112_28_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram29_left.bind (run row12112Orientation.signs 10 0x3298927693659582658293729286768386738632))).map Grid.toRows)
private def box12112_28_gram30_run0 : Option (Grid 12) := box12112_28_gram30_run0Rows.map Grid.ofRows
private theorem box12112_28_gram30_run0_eq : (box12112_28_gram29_left.bind (run row12112Orientation.signs 10 0x3298927693659582658293729286768386738632)) = box12112_28_gram30_run0 := by decide +kernel

private theorem box12112_28_gram30_run : box12112_28_gram29_left.bind (run row12112Orientation.signs 10 0x3298927693659582658293729286768386738632) = box12112_28_gram30_run0 :=
  box12112_28_gram30_run0_eq

def box12112_28_gram30 : Tree 12 := .close 10 0x3298927693659582658293729286768386738632
private theorem box12112_28_gram30_checked : box12112_28_gram30.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram29_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram30_run (by decide +kernel)

private def box12112_28_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram29_right.bind (run row12112Orientation.signs 7 0x6398936595829372928686326532))).map Grid.toRows)
private def box12112_28_gram31_run0 : Option (Grid 12) := box12112_28_gram31_run0Rows.map Grid.ofRows
private theorem box12112_28_gram31_run0_eq : (box12112_28_gram29_right.bind (run row12112Orientation.signs 7 0x6398936595829372928686326532)) = box12112_28_gram31_run0 := by decide +kernel

private theorem box12112_28_gram31_run : box12112_28_gram29_right.bind (run row12112Orientation.signs 7 0x6398936595829372928686326532) = box12112_28_gram31_run0 :=
  box12112_28_gram31_run0_eq

def box12112_28_gram31 : Tree 12 := .close 7 0x6398936595829372928686326532
private theorem box12112_28_gram31_checked : box12112_28_gram31.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram29_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram31_run (by decide +kernel)

def box12112_28_gram29 : Tree 12 := .split 1 0x7283 3 6 (-108424306657245) box12112_28_gram30 box12112_28_gram31
private theorem box12112_28_gram29_checked : box12112_28_gram29.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram28_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram29_run box12112_28_gram29_left_eq box12112_28_gram29_right_eq box12112_28_gram30_checked box12112_28_gram31_checked

private def box12112_28_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram28_right.bind (run row12112Orientation.signs 24 0x439693846483438284328431431043828431423140314310421040314310438140318132438121808132428581638632))).map Grid.toRows)
private def box12112_28_gram32_run0 : Option (Grid 12) := box12112_28_gram32_run0Rows.map Grid.ofRows
private theorem box12112_28_gram32_run0_eq : (box12112_28_gram28_right.bind (run row12112Orientation.signs 24 0x439693846483438284328431431043828431423140314310421040314310438140318132438121808132428581638632)) = box12112_28_gram32_run0 := by decide +kernel

private theorem box12112_28_gram32_run : box12112_28_gram28_right.bind (run row12112Orientation.signs 24 0x439693846483438284328431431043828431423140314310421040314310438140318132438121808132428581638632) = box12112_28_gram32_run0 :=
  box12112_28_gram32_run0_eq

def box12112_28_gram32 : Tree 12 := .close 24 0x439693846483438284328431431043828431423140314310421040314310438140318132438121808132428581638632
private theorem box12112_28_gram32_checked : box12112_28_gram32.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram28_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram32_run (by decide +kernel)

def box12112_28_gram28 : Tree 12 := .split 3 0x613060322130 2 8 (-91190858566900) box12112_28_gram29 box12112_28_gram32
private theorem box12112_28_gram28_checked : box12112_28_gram28.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram27_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram28_run box12112_28_gram28_left_eq box12112_28_gram28_right_eq box12112_28_gram29_checked box12112_28_gram32_checked

private def box12112_28_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram27_right.bind (run row12112Orientation.signs 10 0x6398867393626398936292719286728386322130))).map Grid.toRows)
private def box12112_28_gram33_run0 : Option (Grid 12) := box12112_28_gram33_run0Rows.map Grid.ofRows
private theorem box12112_28_gram33_run0_eq : (box12112_28_gram27_right.bind (run row12112Orientation.signs 10 0x6398867393626398936292719286728386322130)) = box12112_28_gram33_run0 := by decide +kernel

private theorem box12112_28_gram33_run : box12112_28_gram27_right.bind (run row12112Orientation.signs 10 0x6398867393626398936292719286728386322130) = box12112_28_gram33_run0 :=
  box12112_28_gram33_run0_eq

def box12112_28_gram33 : Tree 12 := .close 10 0x6398867393626398936292719286728386322130
private theorem box12112_28_gram33_checked : box12112_28_gram33.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram27_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram33_run (by decide +kernel)

def box12112_28_gram27 : Tree 12 := .split 2 0x86736173 2 3 (49830672487037) box12112_28_gram28 box12112_28_gram33
private theorem box12112_28_gram27_checked : box12112_28_gram27.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram26_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram27_run box12112_28_gram27_left_eq box12112_28_gram27_right_eq box12112_28_gram28_checked box12112_28_gram33_checked

private def box12112_28_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram26_right.bind (run row12112Orientation.signs 1 0x8673))).map Grid.toRows)
private def box12112_28_gram34_run0 : Option (Grid 12) := box12112_28_gram34_run0Rows.map Grid.ofRows
private theorem box12112_28_gram34_run0_eq : (box12112_28_gram26_right.bind (run row12112Orientation.signs 1 0x8673)) = box12112_28_gram34_run0 := by decide +kernel

private theorem box12112_28_gram34_run : box12112_28_gram26_right.bind (run row12112Orientation.signs 1 0x8673) = box12112_28_gram34_run0 :=
  box12112_28_gram34_run0_eq

private def box12112_28_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram34_run0 0 0 2 3 (49830672487037) false).map Grid.toRows)
private def box12112_28_gram34_left : Option (Grid 12) := box12112_28_gram34_leftRows.map Grid.ofRows
private theorem box12112_28_gram34_left_eq : splitChild? row12112Orientation.signs box12112_28_gram34_run0 0 0 2 3 (49830672487037) false = box12112_28_gram34_left := by decide +kernel

private def box12112_28_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram34_run0 0 0 2 3 (49830672487037) true).map Grid.toRows)
private def box12112_28_gram34_right : Option (Grid 12) := box12112_28_gram34_rightRows.map Grid.ofRows
private theorem box12112_28_gram34_right_eq : splitChild? row12112Orientation.signs box12112_28_gram34_run0 0 0 2 3 (49830672487037) true = box12112_28_gram34_right := by decide +kernel

private def box12112_28_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram34_left.bind (run row12112Orientation.signs 4 0x6132613060322130))).map Grid.toRows)
private def box12112_28_gram35_run0 : Option (Grid 12) := box12112_28_gram35_run0Rows.map Grid.ofRows
private theorem box12112_28_gram35_run0_eq : (box12112_28_gram34_left.bind (run row12112Orientation.signs 4 0x6132613060322130)) = box12112_28_gram35_run0 := by decide +kernel

private theorem box12112_28_gram35_run : box12112_28_gram34_left.bind (run row12112Orientation.signs 4 0x6132613060322130) = box12112_28_gram35_run0 :=
  box12112_28_gram35_run0_eq

private def box12112_28_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram35_run0 0 0 2 8 (-91190858566900) false).map Grid.toRows)
private def box12112_28_gram35_left : Option (Grid 12) := box12112_28_gram35_leftRows.map Grid.ofRows
private theorem box12112_28_gram35_left_eq : splitChild? row12112Orientation.signs box12112_28_gram35_run0 0 0 2 8 (-91190858566900) false = box12112_28_gram35_left := by decide +kernel

private def box12112_28_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram35_run0 0 0 2 8 (-91190858566900) true).map Grid.toRows)
private def box12112_28_gram35_right : Option (Grid 12) := box12112_28_gram35_rightRows.map Grid.ofRows
private theorem box12112_28_gram35_right_eq : splitChild? row12112Orientation.signs box12112_28_gram35_run0 0 0 2 8 (-91190858566900) true = box12112_28_gram35_right := by decide +kernel

private def box12112_28_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram35_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_28_gram36_run0 : Option (Grid 12) := box12112_28_gram36_run0Rows.map Grid.ofRows
private theorem box12112_28_gram36_run0_eq : (box12112_28_gram35_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_28_gram36_run0 := by decide +kernel

private theorem box12112_28_gram36_run : box12112_28_gram35_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_28_gram36_run0 :=
  box12112_28_gram36_run0_eq

private def box12112_28_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram36_run0 0 0 3 6 (-84900676253817) false).map Grid.toRows)
private def box12112_28_gram36_left : Option (Grid 12) := box12112_28_gram36_leftRows.map Grid.ofRows
private theorem box12112_28_gram36_left_eq : splitChild? row12112Orientation.signs box12112_28_gram36_run0 0 0 3 6 (-84900676253817) false = box12112_28_gram36_left := by decide +kernel

private def box12112_28_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram36_run0 0 0 3 6 (-84900676253817) true).map Grid.toRows)
private def box12112_28_gram36_right : Option (Grid 12) := box12112_28_gram36_rightRows.map Grid.ofRows
private theorem box12112_28_gram36_right_eq : splitChild? row12112Orientation.signs box12112_28_gram36_run0 0 0 3 6 (-84900676253817) true = box12112_28_gram36_right := by decide +kernel

private def box12112_28_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram36_left.bind (run row12112Orientation.signs 3 0x958292868632))).map Grid.toRows)
private def box12112_28_gram37_run0 : Option (Grid 12) := box12112_28_gram37_run0Rows.map Grid.ofRows
private theorem box12112_28_gram37_run0_eq : (box12112_28_gram36_left.bind (run row12112Orientation.signs 3 0x958292868632)) = box12112_28_gram37_run0 := by decide +kernel

private theorem box12112_28_gram37_run : box12112_28_gram36_left.bind (run row12112Orientation.signs 3 0x958292868632) = box12112_28_gram37_run0 :=
  box12112_28_gram37_run0_eq

private def box12112_28_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram37_run0 0 0 2 3 (39304517372873) false).map Grid.toRows)
private def box12112_28_gram37_left : Option (Grid 12) := box12112_28_gram37_leftRows.map Grid.ofRows
private theorem box12112_28_gram37_left_eq : splitChild? row12112Orientation.signs box12112_28_gram37_run0 0 0 2 3 (39304517372873) false = box12112_28_gram37_left := by decide +kernel

private def box12112_28_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram37_run0 0 0 2 3 (39304517372873) true).map Grid.toRows)
private def box12112_28_gram37_right : Option (Grid 12) := box12112_28_gram37_rightRows.map Grid.ofRows
private theorem box12112_28_gram37_right_eq : splitChild? row12112Orientation.signs box12112_28_gram37_run0 0 0 2 3 (39304517372873) true = box12112_28_gram37_right := by decide +kernel

private def box12112_28_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram37_left.bind (run row12112Orientation.signs 6 0x639893655382936286326532))).map Grid.toRows)
private def box12112_28_gram38_run0 : Option (Grid 12) := box12112_28_gram38_run0Rows.map Grid.ofRows
private theorem box12112_28_gram38_run0_eq : (box12112_28_gram37_left.bind (run row12112Orientation.signs 6 0x639893655382936286326532)) = box12112_28_gram38_run0 := by decide +kernel

private theorem box12112_28_gram38_run : box12112_28_gram37_left.bind (run row12112Orientation.signs 6 0x639893655382936286326532) = box12112_28_gram38_run0 :=
  box12112_28_gram38_run0_eq

def box12112_28_gram38 : Tree 12 := .close 6 0x639893655382936286326532
private theorem box12112_28_gram38_checked : box12112_28_gram38.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram37_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram38_run (by decide +kernel)

private def box12112_28_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram37_right.bind (run row12112Orientation.signs 8 0x92869276768392839362863292712130))).map Grid.toRows)
private def box12112_28_gram39_run0 : Option (Grid 12) := box12112_28_gram39_run0Rows.map Grid.ofRows
private theorem box12112_28_gram39_run0_eq : (box12112_28_gram37_right.bind (run row12112Orientation.signs 8 0x92869276768392839362863292712130)) = box12112_28_gram39_run0 := by decide +kernel

private theorem box12112_28_gram39_run : box12112_28_gram37_right.bind (run row12112Orientation.signs 8 0x92869276768392839362863292712130) = box12112_28_gram39_run0 :=
  box12112_28_gram39_run0_eq

def box12112_28_gram39 : Tree 12 := .close 8 0x92869276768392839362863292712130
private theorem box12112_28_gram39_checked : box12112_28_gram39.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram37_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram39_run (by decide +kernel)

def box12112_28_gram37 : Tree 12 := .split 3 0x958292868632 2 3 (39304517372873) box12112_28_gram38 box12112_28_gram39
private theorem box12112_28_gram37_checked : box12112_28_gram37.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram36_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram37_run box12112_28_gram37_left_eq box12112_28_gram37_right_eq box12112_28_gram38_checked box12112_28_gram39_checked

private theorem box12112_28_gram40_run : box12112_28_gram36_right.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram36_right :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram36_right

private def box12112_28_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram36_right 0 0 2 3 (39304517372873) false).map Grid.toRows)
private def box12112_28_gram40_left : Option (Grid 12) := box12112_28_gram40_leftRows.map Grid.ofRows
private theorem box12112_28_gram40_left_eq : splitChild? row12112Orientation.signs box12112_28_gram36_right 0 0 2 3 (39304517372873) false = box12112_28_gram40_left := by decide +kernel

private def box12112_28_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram36_right 0 0 2 3 (39304517372873) true).map Grid.toRows)
private def box12112_28_gram40_right : Option (Grid 12) := box12112_28_gram40_rightRows.map Grid.ofRows
private theorem box12112_28_gram40_right_eq : splitChild? row12112Orientation.signs box12112_28_gram36_right 0 0 2 3 (39304517372873) true = box12112_28_gram40_right := by decide +kernel

private def box12112_28_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram40_left.bind (run row12112Orientation.signs 10 0x9862863282969276928393629286768372838632))).map Grid.toRows)
private def box12112_28_gram41_run0 : Option (Grid 12) := box12112_28_gram41_run0Rows.map Grid.ofRows
private theorem box12112_28_gram41_run0_eq : (box12112_28_gram40_left.bind (run row12112Orientation.signs 10 0x9862863282969276928393629286768372838632)) = box12112_28_gram41_run0 := by decide +kernel

private theorem box12112_28_gram41_run : box12112_28_gram40_left.bind (run row12112Orientation.signs 10 0x9862863282969276928393629286768372838632) = box12112_28_gram41_run0 :=
  box12112_28_gram41_run0_eq

def box12112_28_gram41 : Tree 12 := .close 10 0x9862863282969276928393629286768372838632
private theorem box12112_28_gram41_checked : box12112_28_gram41.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram40_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram41_run (by decide +kernel)

private def box12112_28_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram40_right.bind (run row12112Orientation.signs 11 0x97629287729692867683928372839362863292712130))).map Grid.toRows)
private def box12112_28_gram42_run0 : Option (Grid 12) := box12112_28_gram42_run0Rows.map Grid.ofRows
private theorem box12112_28_gram42_run0_eq : (box12112_28_gram40_right.bind (run row12112Orientation.signs 11 0x97629287729692867683928372839362863292712130)) = box12112_28_gram42_run0 := by decide +kernel

private theorem box12112_28_gram42_run : box12112_28_gram40_right.bind (run row12112Orientation.signs 11 0x97629287729692867683928372839362863292712130) = box12112_28_gram42_run0 :=
  box12112_28_gram42_run0_eq

def box12112_28_gram42 : Tree 12 := .close 11 0x97629287729692867683928372839362863292712130
private theorem box12112_28_gram42_checked : box12112_28_gram42.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram40_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram42_run (by decide +kernel)

def box12112_28_gram40 : Tree 12 := .split 0 0x0 2 3 (39304517372873) box12112_28_gram41 box12112_28_gram42
private theorem box12112_28_gram40_checked : box12112_28_gram40.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram36_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram40_run box12112_28_gram40_left_eq box12112_28_gram40_right_eq box12112_28_gram41_checked box12112_28_gram42_checked

def box12112_28_gram36 : Tree 12 := .split 1 0x7283 3 6 (-84900676253817) box12112_28_gram37 box12112_28_gram40
private theorem box12112_28_gram36_checked : box12112_28_gram36.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram35_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram36_run box12112_28_gram36_left_eq box12112_28_gram36_right_eq box12112_28_gram37_checked box12112_28_gram40_checked

private def box12112_28_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram35_right.bind (run row12112Orientation.signs 32 0x218661848264648342838463426386436482438284322180431042834382843142314031431042104031431043814031813261324381218081322180428581638632))).map Grid.toRows)
private def box12112_28_gram43_run0 : Option (Grid 12) := box12112_28_gram43_run0Rows.map Grid.ofRows
private theorem box12112_28_gram43_run0_eq : (box12112_28_gram35_right.bind (run row12112Orientation.signs 32 0x218661848264648342838463426386436482438284322180431042834382843142314031431042104031431043814031813261324381218081322180428581638632)) = box12112_28_gram43_run0 := by decide +kernel

private def box12112_28_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram43_run0.bind (run row12112Orientation.signs 1 0x2186))).map Grid.toRows)
private def box12112_28_gram43_run32 : Option (Grid 12) := box12112_28_gram43_run32Rows.map Grid.ofRows
private theorem box12112_28_gram43_run32_eq : (box12112_28_gram43_run0.bind (run row12112Orientation.signs 1 0x2186)) = box12112_28_gram43_run32 := by decide +kernel

private theorem box12112_28_gram43_run : box12112_28_gram35_right.bind (run row12112Orientation.signs 33 0x218661848264648342838463426386436482438284322180431042834382843142314031431042104031431043814031813261324381218081322180428581638632) = box12112_28_gram43_run32 :=
  run_from_eq row12112Orientation.signs 32 1 0x218661848264648342838463426386436482438284322180431042834382843142314031431042104031431043814031813261324381218081322180428581638632 box12112_28_gram43_run0_eq (box12112_28_gram43_run32_eq)

def box12112_28_gram43 : Tree 12 := .close 33 0x218661848264648342838463426386436482438284322180431042834382843142314031431042104031431043814031813261324381218081322180428581638632
private theorem box12112_28_gram43_checked : box12112_28_gram43.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram35_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram43_run (by decide +kernel)

def box12112_28_gram35 : Tree 12 := .split 4 0x6132613060322130 2 8 (-91190858566900) box12112_28_gram36 box12112_28_gram43
private theorem box12112_28_gram35_checked : box12112_28_gram35.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram34_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram35_run box12112_28_gram35_left_eq box12112_28_gram35_right_eq box12112_28_gram36_checked box12112_28_gram43_checked

private def box12112_28_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram34_right.bind (run row12112Orientation.signs 4 0x6132613060322130))).map Grid.toRows)
private def box12112_28_gram44_run0 : Option (Grid 12) := box12112_28_gram44_run0Rows.map Grid.ofRows
private theorem box12112_28_gram44_run0_eq : (box12112_28_gram34_right.bind (run row12112Orientation.signs 4 0x6132613060322130)) = box12112_28_gram44_run0 := by decide +kernel

private theorem box12112_28_gram44_run : box12112_28_gram34_right.bind (run row12112Orientation.signs 4 0x6132613060322130) = box12112_28_gram44_run0 :=
  box12112_28_gram44_run0_eq

private def box12112_28_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram44_run0 0 0 2 8 (-91190858566900) false).map Grid.toRows)
private def box12112_28_gram44_left : Option (Grid 12) := box12112_28_gram44_leftRows.map Grid.ofRows
private theorem box12112_28_gram44_left_eq : splitChild? row12112Orientation.signs box12112_28_gram44_run0 0 0 2 8 (-91190858566900) false = box12112_28_gram44_left := by decide +kernel

private def box12112_28_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram44_run0 0 0 2 8 (-91190858566900) true).map Grid.toRows)
private def box12112_28_gram44_right : Option (Grid 12) := box12112_28_gram44_rightRows.map Grid.ofRows
private theorem box12112_28_gram44_right_eq : splitChild? row12112Orientation.signs box12112_28_gram44_run0 0 0 2 8 (-91190858566900) true = box12112_28_gram44_right := by decide +kernel

private def box12112_28_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram44_left.bind (run row12112Orientation.signs 9 0x927191828132713292867283816353828632))).map Grid.toRows)
private def box12112_28_gram45_run0 : Option (Grid 12) := box12112_28_gram45_run0Rows.map Grid.ofRows
private theorem box12112_28_gram45_run0_eq : (box12112_28_gram44_left.bind (run row12112Orientation.signs 9 0x927191828132713292867283816353828632)) = box12112_28_gram45_run0 := by decide +kernel

private theorem box12112_28_gram45_run : box12112_28_gram44_left.bind (run row12112Orientation.signs 9 0x927191828132713292867283816353828632) = box12112_28_gram45_run0 :=
  box12112_28_gram45_run0_eq

private def box12112_28_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram45_run0 0 0 3 6 (-84900676253817) false).map Grid.toRows)
private def box12112_28_gram45_left : Option (Grid 12) := box12112_28_gram45_leftRows.map Grid.ofRows
private theorem box12112_28_gram45_left_eq : splitChild? row12112Orientation.signs box12112_28_gram45_run0 0 0 3 6 (-84900676253817) false = box12112_28_gram45_left := by decide +kernel

private def box12112_28_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram45_run0 0 0 3 6 (-84900676253817) true).map Grid.toRows)
private def box12112_28_gram45_right : Option (Grid 12) := box12112_28_gram45_rightRows.map Grid.ofRows
private theorem box12112_28_gram45_right_eq : splitChild? row12112Orientation.signs box12112_28_gram45_run0 0 0 3 6 (-84900676253817) true = box12112_28_gram45_right := by decide +kernel

private def box12112_28_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram45_left.bind (run row12112Orientation.signs 11 0x92859563658293626398928686739562936286326532))).map Grid.toRows)
private def box12112_28_gram46_run0 : Option (Grid 12) := box12112_28_gram46_run0Rows.map Grid.ofRows
private theorem box12112_28_gram46_run0_eq : (box12112_28_gram45_left.bind (run row12112Orientation.signs 11 0x92859563658293626398928686739562936286326532)) = box12112_28_gram46_run0 := by decide +kernel

private theorem box12112_28_gram46_run : box12112_28_gram45_left.bind (run row12112Orientation.signs 11 0x92859563658293626398928686739562936286326532) = box12112_28_gram46_run0 :=
  box12112_28_gram46_run0_eq

def box12112_28_gram46 : Tree 12 := .close 11 0x92859563658293626398928686739562936286326532
private theorem box12112_28_gram46_checked : box12112_28_gram46.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram45_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram46_run (by decide +kernel)

private def box12112_28_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram45_right.bind (run row12112Orientation.signs 2 0x92868632))).map Grid.toRows)
private def box12112_28_gram47_run0 : Option (Grid 12) := box12112_28_gram47_run0Rows.map Grid.ofRows
private theorem box12112_28_gram47_run0_eq : (box12112_28_gram45_right.bind (run row12112Orientation.signs 2 0x92868632)) = box12112_28_gram47_run0 := by decide +kernel

private theorem box12112_28_gram47_run : box12112_28_gram45_right.bind (run row12112Orientation.signs 2 0x92868632) = box12112_28_gram47_run0 :=
  box12112_28_gram47_run0_eq

private def box12112_28_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram47_run0 0 0 2 3 (60356827601201) false).map Grid.toRows)
private def box12112_28_gram47_left : Option (Grid 12) := box12112_28_gram47_leftRows.map Grid.ofRows
private theorem box12112_28_gram47_left_eq : splitChild? row12112Orientation.signs box12112_28_gram47_run0 0 0 2 3 (60356827601201) false = box12112_28_gram47_left := by decide +kernel

private def box12112_28_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram47_run0 0 0 2 3 (60356827601201) true).map Grid.toRows)
private def box12112_28_gram47_right : Option (Grid 12) := box12112_28_gram47_rightRows.map Grid.ofRows
private theorem box12112_28_gram47_right_eq : splitChild? row12112Orientation.signs box12112_28_gram47_run0 0 0 2 3 (60356827601201) true = box12112_28_gram47_right := by decide +kernel

private def box12112_28_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram47_left.bind (run row12112Orientation.signs 12 0x928692769285768395635382956293628632653292712130))).map Grid.toRows)
private def box12112_28_gram48_run0 : Option (Grid 12) := box12112_28_gram48_run0Rows.map Grid.ofRows
private theorem box12112_28_gram48_run0_eq : (box12112_28_gram47_left.bind (run row12112Orientation.signs 12 0x928692769285768395635382956293628632653292712130)) = box12112_28_gram48_run0 := by decide +kernel

private theorem box12112_28_gram48_run : box12112_28_gram47_left.bind (run row12112Orientation.signs 12 0x928692769285768395635382956293628632653292712130) = box12112_28_gram48_run0 :=
  box12112_28_gram48_run0_eq

def box12112_28_gram48 : Tree 12 := .close 12 0x928692769285768395635382956293628632653292712130
private theorem box12112_28_gram48_checked : box12112_28_gram48.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram47_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram48_run (by decide +kernel)

private def box12112_28_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram47_right.bind (run row12112Orientation.signs 11 0x92769285768372839563956293628632653292712130))).map Grid.toRows)
private def box12112_28_gram49_run0 : Option (Grid 12) := box12112_28_gram49_run0Rows.map Grid.ofRows
private theorem box12112_28_gram49_run0_eq : (box12112_28_gram47_right.bind (run row12112Orientation.signs 11 0x92769285768372839563956293628632653292712130)) = box12112_28_gram49_run0 := by decide +kernel

private theorem box12112_28_gram49_run : box12112_28_gram47_right.bind (run row12112Orientation.signs 11 0x92769285768372839563956293628632653292712130) = box12112_28_gram49_run0 :=
  box12112_28_gram49_run0_eq

def box12112_28_gram49 : Tree 12 := .close 11 0x92769285768372839563956293628632653292712130
private theorem box12112_28_gram49_checked : box12112_28_gram49.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram47_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram49_run (by decide +kernel)

def box12112_28_gram47 : Tree 12 := .split 2 0x92868632 2 3 (60356827601201) box12112_28_gram48 box12112_28_gram49
private theorem box12112_28_gram47_checked : box12112_28_gram47.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram45_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram47_run box12112_28_gram47_left_eq box12112_28_gram47_right_eq box12112_28_gram48_checked box12112_28_gram49_checked

def box12112_28_gram45 : Tree 12 := .split 9 0x927191828132713292867283816353828632 3 6 (-84900676253817) box12112_28_gram46 box12112_28_gram47
private theorem box12112_28_gram45_checked : box12112_28_gram45.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram44_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram45_run box12112_28_gram45_left_eq box12112_28_gram45_right_eq box12112_28_gram46_checked box12112_28_gram47_checked

private def box12112_28_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram44_right.bind (run row12112Orientation.signs 10 0x9271918251329286428572835183538286328132))).map Grid.toRows)
private def box12112_28_gram50_run0 : Option (Grid 12) := box12112_28_gram50_run0Rows.map Grid.ofRows
private theorem box12112_28_gram50_run0_eq : (box12112_28_gram44_right.bind (run row12112Orientation.signs 10 0x9271918251329286428572835183538286328132)) = box12112_28_gram50_run0 := by decide +kernel

private theorem box12112_28_gram50_run : box12112_28_gram44_right.bind (run row12112Orientation.signs 10 0x9271918251329286428572835183538286328132) = box12112_28_gram50_run0 :=
  box12112_28_gram50_run0_eq

private def box12112_28_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram50_run0 0 0 3 6 (-84900676253817) false).map Grid.toRows)
private def box12112_28_gram50_left : Option (Grid 12) := box12112_28_gram50_leftRows.map Grid.ofRows
private theorem box12112_28_gram50_left_eq : splitChild? row12112Orientation.signs box12112_28_gram50_run0 0 0 3 6 (-84900676253817) false = box12112_28_gram50_left := by decide +kernel

private def box12112_28_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram50_run0 0 0 3 6 (-84900676253817) true).map Grid.toRows)
private def box12112_28_gram50_right : Option (Grid 12) := box12112_28_gram50_rightRows.map Grid.ofRows
private theorem box12112_28_gram50_right_eq : splitChild? row12112Orientation.signs box12112_28_gram50_run0 0 0 3 6 (-84900676253817) true = box12112_28_gram50_right := by decide +kernel

private def box12112_28_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram50_left.bind (run row12112Orientation.signs 13 0x8296928595639582658295628632653263989283936292868632))).map Grid.toRows)
private def box12112_28_gram51_run0 : Option (Grid 12) := box12112_28_gram51_run0Rows.map Grid.ofRows
private theorem box12112_28_gram51_run0_eq : (box12112_28_gram50_left.bind (run row12112Orientation.signs 13 0x8296928595639582658295628632653263989283936292868632)) = box12112_28_gram51_run0 := by decide +kernel

private theorem box12112_28_gram51_run : box12112_28_gram50_left.bind (run row12112Orientation.signs 13 0x8296928595639582658295628632653263989283936292868632) = box12112_28_gram51_run0 :=
  box12112_28_gram51_run0_eq

def box12112_28_gram51 : Tree 12 := .close 13 0x8296928595639582658295628632653263989283936292868632
private theorem box12112_28_gram51_checked : box12112_28_gram51.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram50_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram51_run (by decide +kernel)

private def box12112_28_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram50_right.bind (run row12112Orientation.signs 10 0x4251549895639562936292839362928393626532))).map Grid.toRows)
private def box12112_28_gram52_run0 : Option (Grid 12) := box12112_28_gram52_run0Rows.map Grid.ofRows
private theorem box12112_28_gram52_run0_eq : (box12112_28_gram50_right.bind (run row12112Orientation.signs 10 0x4251549895639562936292839362928393626532)) = box12112_28_gram52_run0 := by decide +kernel

private theorem box12112_28_gram52_run : box12112_28_gram50_right.bind (run row12112Orientation.signs 10 0x4251549895639562936292839362928393626532) = box12112_28_gram52_run0 :=
  box12112_28_gram52_run0_eq

private def box12112_28_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram52_run0 0 0 2 3 (60356827601201) false).map Grid.toRows)
private def box12112_28_gram52_left : Option (Grid 12) := box12112_28_gram52_leftRows.map Grid.ofRows
private theorem box12112_28_gram52_left_eq : splitChild? row12112Orientation.signs box12112_28_gram52_run0 0 0 2 3 (60356827601201) false = box12112_28_gram52_left := by decide +kernel

private def box12112_28_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram52_run0 0 0 2 3 (60356827601201) true).map Grid.toRows)
private def box12112_28_gram52_right : Option (Grid 12) := box12112_28_gram52_rightRows.map Grid.ofRows
private theorem box12112_28_gram52_right_eq : splitChild? row12112Orientation.signs box12112_28_gram52_run0 0 0 2 3 (60356827601201) true = box12112_28_gram52_right := by decide +kernel

private def box12112_28_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram52_left.bind (run row12112Orientation.signs 7 0x8296927676837283926393628632))).map Grid.toRows)
private def box12112_28_gram53_run0 : Option (Grid 12) := box12112_28_gram53_run0Rows.map Grid.ofRows
private theorem box12112_28_gram53_run0_eq : (box12112_28_gram52_left.bind (run row12112Orientation.signs 7 0x8296927676837283926393628632)) = box12112_28_gram53_run0 := by decide +kernel

private theorem box12112_28_gram53_run : box12112_28_gram52_left.bind (run row12112Orientation.signs 7 0x8296927676837283926393628632) = box12112_28_gram53_run0 :=
  box12112_28_gram53_run0_eq

def box12112_28_gram53 : Tree 12 := .close 7 0x8296927676837283926393628632
private theorem box12112_28_gram53_checked : box12112_28_gram53.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram52_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram53_run (by decide +kernel)

private def box12112_28_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram52_right.bind (run row12112Orientation.signs 4 0x8194918284212130))).map Grid.toRows)
private def box12112_28_gram54_run0 : Option (Grid 12) := box12112_28_gram54_run0Rows.map Grid.ofRows
private theorem box12112_28_gram54_run0_eq : (box12112_28_gram52_right.bind (run row12112Orientation.signs 4 0x8194918284212130)) = box12112_28_gram54_run0 := by decide +kernel

private theorem box12112_28_gram54_run : box12112_28_gram52_right.bind (run row12112Orientation.signs 4 0x8194918284212130) = box12112_28_gram54_run0 :=
  box12112_28_gram54_run0_eq

def box12112_28_gram54 : Tree 12 := .close 4 0x8194918284212130
private theorem box12112_28_gram54_checked : box12112_28_gram54.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram52_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram54_run (by decide +kernel)

def box12112_28_gram52 : Tree 12 := .split 10 0x4251549895639562936292839362928393626532 2 3 (60356827601201) box12112_28_gram53 box12112_28_gram54
private theorem box12112_28_gram52_checked : box12112_28_gram52.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram50_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram52_run box12112_28_gram52_left_eq box12112_28_gram52_right_eq box12112_28_gram53_checked box12112_28_gram54_checked

def box12112_28_gram50 : Tree 12 := .split 10 0x9271918251329286428572835183538286328132 3 6 (-84900676253817) box12112_28_gram51 box12112_28_gram52
private theorem box12112_28_gram50_checked : box12112_28_gram50.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram44_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram50_run box12112_28_gram50_left_eq box12112_28_gram50_right_eq box12112_28_gram51_checked box12112_28_gram52_checked

def box12112_28_gram44 : Tree 12 := .split 4 0x6132613060322130 2 8 (-91190858566900) box12112_28_gram45 box12112_28_gram50
private theorem box12112_28_gram44_checked : box12112_28_gram44.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram34_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram44_run box12112_28_gram44_left_eq box12112_28_gram44_right_eq box12112_28_gram45_checked box12112_28_gram50_checked

def box12112_28_gram34 : Tree 12 := .split 1 0x8673 2 3 (49830672487037) box12112_28_gram35 box12112_28_gram44
private theorem box12112_28_gram34_checked : box12112_28_gram34.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram26_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram34_run box12112_28_gram34_left_eq box12112_28_gram34_right_eq box12112_28_gram35_checked box12112_28_gram44_checked

def box12112_28_gram26 : Tree 12 := .split 0 0x0 3 6 (-96662491455531) box12112_28_gram27 box12112_28_gram34
private theorem box12112_28_gram26_checked : box12112_28_gram26.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram25_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram26_run box12112_28_gram26_left_eq box12112_28_gram26_right_eq box12112_28_gram27_checked box12112_28_gram34_checked

private def box12112_28_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram25_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_28_gram55_run0 : Option (Grid 12) := box12112_28_gram55_run0Rows.map Grid.ofRows
private theorem box12112_28_gram55_run0_eq : (box12112_28_gram25_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_28_gram55_run0 := by decide +kernel

private theorem box12112_28_gram55_run : box12112_28_gram25_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_28_gram55_run0 :=
  box12112_28_gram55_run0_eq

private def box12112_28_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram55_run0 0 0 3 6 (-96662491455531) false).map Grid.toRows)
private def box12112_28_gram55_left : Option (Grid 12) := box12112_28_gram55_leftRows.map Grid.ofRows
private theorem box12112_28_gram55_left_eq : splitChild? row12112Orientation.signs box12112_28_gram55_run0 0 0 3 6 (-96662491455531) false = box12112_28_gram55_left := by decide +kernel

private def box12112_28_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram55_run0 0 0 3 6 (-96662491455531) true).map Grid.toRows)
private def box12112_28_gram55_right : Option (Grid 12) := box12112_28_gram55_rightRows.map Grid.ofRows
private theorem box12112_28_gram55_right_eq : splitChild? row12112Orientation.signs box12112_28_gram55_run0 0 0 3 6 (-96662491455531) true = box12112_28_gram55_right := by decide +kernel

private def box12112_28_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram55_left.bind (run row12112Orientation.signs 1 0x7683))).map Grid.toRows)
private def box12112_28_gram56_run0 : Option (Grid 12) := box12112_28_gram56_run0Rows.map Grid.ofRows
private theorem box12112_28_gram56_run0_eq : (box12112_28_gram55_left.bind (run row12112Orientation.signs 1 0x7683)) = box12112_28_gram56_run0 := by decide +kernel

private theorem box12112_28_gram56_run : box12112_28_gram55_left.bind (run row12112Orientation.signs 1 0x7683) = box12112_28_gram56_run0 :=
  box12112_28_gram56_run0_eq

private def box12112_28_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram56_run0 0 0 2 3 (49830672487037) false).map Grid.toRows)
private def box12112_28_gram56_left : Option (Grid 12) := box12112_28_gram56_leftRows.map Grid.ofRows
private theorem box12112_28_gram56_left_eq : splitChild? row12112Orientation.signs box12112_28_gram56_run0 0 0 2 3 (49830672487037) false = box12112_28_gram56_left := by decide +kernel

private def box12112_28_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram56_run0 0 0 2 3 (49830672487037) true).map Grid.toRows)
private def box12112_28_gram56_right : Option (Grid 12) := box12112_28_gram56_rightRows.map Grid.ofRows
private theorem box12112_28_gram56_right_eq : splitChild? row12112Orientation.signs box12112_28_gram56_run0 0 0 2 3 (49830672487037) true = box12112_28_gram56_right := by decide +kernel

private def box12112_28_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram56_left.bind (run row12112Orientation.signs 9 0x937595877562613072838652653260322130))).map Grid.toRows)
private def box12112_28_gram57_run0 : Option (Grid 12) := box12112_28_gram57_run0Rows.map Grid.ofRows
private theorem box12112_28_gram57_run0_eq : (box12112_28_gram56_left.bind (run row12112Orientation.signs 9 0x937595877562613072838652653260322130)) = box12112_28_gram57_run0 := by decide +kernel

private theorem box12112_28_gram57_run : box12112_28_gram56_left.bind (run row12112Orientation.signs 9 0x937595877562613072838652653260322130) = box12112_28_gram57_run0 :=
  box12112_28_gram57_run0_eq

private def box12112_28_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram57_run0 0 0 2 8 (-49582527694774) false).map Grid.toRows)
private def box12112_28_gram57_left : Option (Grid 12) := box12112_28_gram57_leftRows.map Grid.ofRows
private theorem box12112_28_gram57_left_eq : splitChild? row12112Orientation.signs box12112_28_gram57_run0 0 0 2 8 (-49582527694774) false = box12112_28_gram57_left := by decide +kernel

private def box12112_28_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram57_run0 0 0 2 8 (-49582527694774) true).map Grid.toRows)
private def box12112_28_gram57_right : Option (Grid 12) := box12112_28_gram57_rightRows.map Grid.ofRows
private theorem box12112_28_gram57_right_eq : splitChild? row12112Orientation.signs box12112_28_gram57_run0 0 0 2 8 (-49582527694774) true = box12112_28_gram57_right := by decide +kernel

private def box12112_28_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram57_left.bind (run row12112Orientation.signs 11 0x84318421432121804298928381329287728381638632))).map Grid.toRows)
private def box12112_28_gram58_run0 : Option (Grid 12) := box12112_28_gram58_run0Rows.map Grid.ofRows
private theorem box12112_28_gram58_run0_eq : (box12112_28_gram57_left.bind (run row12112Orientation.signs 11 0x84318421432121804298928381329287728381638632)) = box12112_28_gram58_run0 := by decide +kernel

private theorem box12112_28_gram58_run : box12112_28_gram57_left.bind (run row12112Orientation.signs 11 0x84318421432121804298928381329287728381638632) = box12112_28_gram58_run0 :=
  box12112_28_gram58_run0_eq

def box12112_28_gram58 : Tree 12 := .close 11 0x84318421432121804298928381329287728381638632
private theorem box12112_28_gram58_checked : box12112_28_gram58.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram57_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram58_run (by decide +kernel)

private def box12112_28_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram57_right.bind (run row12112Orientation.signs 6 0x843143212180429892838132))).map Grid.toRows)
private def box12112_28_gram59_run0 : Option (Grid 12) := box12112_28_gram59_run0Rows.map Grid.ofRows
private theorem box12112_28_gram59_run0_eq : (box12112_28_gram57_right.bind (run row12112Orientation.signs 6 0x843143212180429892838132)) = box12112_28_gram59_run0 := by decide +kernel

private theorem box12112_28_gram59_run : box12112_28_gram57_right.bind (run row12112Orientation.signs 6 0x843143212180429892838132) = box12112_28_gram59_run0 :=
  box12112_28_gram59_run0_eq

def box12112_28_gram59 : Tree 12 := .close 6 0x843143212180429892838132
private theorem box12112_28_gram59_checked : box12112_28_gram59.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram57_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram59_run (by decide +kernel)

def box12112_28_gram57 : Tree 12 := .split 9 0x937595877562613072838652653260322130 2 8 (-49582527694774) box12112_28_gram58 box12112_28_gram59
private theorem box12112_28_gram57_checked : box12112_28_gram57.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram56_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram57_run box12112_28_gram57_left_eq box12112_28_gram57_right_eq box12112_28_gram58_checked box12112_28_gram59_checked

private def box12112_28_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram56_right.bind (run row12112Orientation.signs 6 0x843184214321421081322130))).map Grid.toRows)
private def box12112_28_gram60_run0 : Option (Grid 12) := box12112_28_gram60_run0Rows.map Grid.ofRows
private theorem box12112_28_gram60_run0_eq : (box12112_28_gram56_right.bind (run row12112Orientation.signs 6 0x843184214321421081322130)) = box12112_28_gram60_run0 := by decide +kernel

private theorem box12112_28_gram60_run : box12112_28_gram56_right.bind (run row12112Orientation.signs 6 0x843184214321421081322130) = box12112_28_gram60_run0 :=
  box12112_28_gram60_run0_eq

def box12112_28_gram60 : Tree 12 := .close 6 0x843184214321421081322130
private theorem box12112_28_gram60_checked : box12112_28_gram60.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram56_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram60_run (by decide +kernel)

def box12112_28_gram56 : Tree 12 := .split 1 0x7683 2 3 (49830672487037) box12112_28_gram57 box12112_28_gram60
private theorem box12112_28_gram56_checked : box12112_28_gram56.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram55_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram56_run box12112_28_gram56_left_eq box12112_28_gram56_right_eq box12112_28_gram57_checked box12112_28_gram60_checked

private theorem box12112_28_gram61_run : box12112_28_gram55_right.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram55_right :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram55_right

private def box12112_28_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram55_right 0 0 2 3 (49830672487037) false).map Grid.toRows)
private def box12112_28_gram61_left : Option (Grid 12) := box12112_28_gram61_leftRows.map Grid.ofRows
private theorem box12112_28_gram61_left_eq : splitChild? row12112Orientation.signs box12112_28_gram55_right 0 0 2 3 (49830672487037) false = box12112_28_gram61_left := by decide +kernel

private def box12112_28_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram55_right 0 0 2 3 (49830672487037) true).map Grid.toRows)
private def box12112_28_gram61_right : Option (Grid 12) := box12112_28_gram61_rightRows.map Grid.ofRows
private theorem box12112_28_gram61_right_eq : splitChild? row12112Orientation.signs box12112_28_gram55_right 0 0 2 3 (49830672487037) true = box12112_28_gram61_right := by decide +kernel

private def box12112_28_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram61_left.bind (run row12112Orientation.signs 17 0x84318421432121804298928381322180938692868163863261326130865265322130))).map Grid.toRows)
private def box12112_28_gram62_run0 : Option (Grid 12) := box12112_28_gram62_run0Rows.map Grid.ofRows
private theorem box12112_28_gram62_run0_eq : (box12112_28_gram61_left.bind (run row12112Orientation.signs 17 0x84318421432121804298928381322180938692868163863261326130865265322130)) = box12112_28_gram62_run0 := by decide +kernel

private theorem box12112_28_gram62_run : box12112_28_gram61_left.bind (run row12112Orientation.signs 17 0x84318421432121804298928381322180938692868163863261326130865265322130) = box12112_28_gram62_run0 :=
  box12112_28_gram62_run0_eq

def box12112_28_gram62 : Tree 12 := .close 17 0x84318421432121804298928381322180938692868163863261326130865265322130
private theorem box12112_28_gram62_checked : box12112_28_gram62.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram61_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram62_run (by decide +kernel)

private def box12112_28_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram61_right.bind (run row12112Orientation.signs 6 0x843184214321421081322130))).map Grid.toRows)
private def box12112_28_gram63_run0 : Option (Grid 12) := box12112_28_gram63_run0Rows.map Grid.ofRows
private theorem box12112_28_gram63_run0_eq : (box12112_28_gram61_right.bind (run row12112Orientation.signs 6 0x843184214321421081322130)) = box12112_28_gram63_run0 := by decide +kernel

private theorem box12112_28_gram63_run : box12112_28_gram61_right.bind (run row12112Orientation.signs 6 0x843184214321421081322130) = box12112_28_gram63_run0 :=
  box12112_28_gram63_run0_eq

def box12112_28_gram63 : Tree 12 := .close 6 0x843184214321421081322130
private theorem box12112_28_gram63_checked : box12112_28_gram63.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram61_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram63_run (by decide +kernel)

def box12112_28_gram61 : Tree 12 := .split 0 0x0 2 3 (49830672487037) box12112_28_gram62 box12112_28_gram63
private theorem box12112_28_gram61_checked : box12112_28_gram61.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram55_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram61_run box12112_28_gram61_left_eq box12112_28_gram61_right_eq box12112_28_gram62_checked box12112_28_gram63_checked

def box12112_28_gram55 : Tree 12 := .split 1 0x4285 3 6 (-96662491455531) box12112_28_gram56 box12112_28_gram61
private theorem box12112_28_gram55_checked : box12112_28_gram55.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram25_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram55_run box12112_28_gram55_left_eq box12112_28_gram55_right_eq box12112_28_gram56_checked box12112_28_gram61_checked

def box12112_28_gram25 : Tree 12 := .split 0 0x0 2 8 (-70386693130837) box12112_28_gram26 box12112_28_gram55
private theorem box12112_28_gram25_checked : box12112_28_gram25.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram24_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram25_run box12112_28_gram25_left_eq box12112_28_gram25_right_eq box12112_28_gram26_checked box12112_28_gram55_checked

private def box12112_28_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram24_right.bind (run row12112Orientation.signs 10 0x2130421032602130653260323260726360326320))).map Grid.toRows)
private def box12112_28_gram64_run0 : Option (Grid 12) := box12112_28_gram64_run0Rows.map Grid.ofRows
private theorem box12112_28_gram64_run0_eq : (box12112_28_gram24_right.bind (run row12112Orientation.signs 10 0x2130421032602130653260323260726360326320)) = box12112_28_gram64_run0 := by decide +kernel

private theorem box12112_28_gram64_run : box12112_28_gram24_right.bind (run row12112Orientation.signs 10 0x2130421032602130653260323260726360326320) = box12112_28_gram64_run0 :=
  box12112_28_gram64_run0_eq

private def box12112_28_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram64_run0 0 0 2 8 (-70386693130837) false).map Grid.toRows)
private def box12112_28_gram64_left : Option (Grid 12) := box12112_28_gram64_leftRows.map Grid.ofRows
private theorem box12112_28_gram64_left_eq : splitChild? row12112Orientation.signs box12112_28_gram64_run0 0 0 2 8 (-70386693130837) false = box12112_28_gram64_left := by decide +kernel

private def box12112_28_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram64_run0 0 0 2 8 (-70386693130837) true).map Grid.toRows)
private def box12112_28_gram64_right : Option (Grid 12) := box12112_28_gram64_rightRows.map Grid.ofRows
private theorem box12112_28_gram64_right_eq : splitChild? row12112Orientation.signs box12112_28_gram64_run0 0 0 2 8 (-70386693130837) true = box12112_28_gram64_right := by decide +kernel

private def box12112_28_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram64_left.bind (run row12112Orientation.signs 2 0x72838632))).map Grid.toRows)
private def box12112_28_gram65_run0 : Option (Grid 12) := box12112_28_gram65_run0Rows.map Grid.ofRows
private theorem box12112_28_gram65_run0_eq : (box12112_28_gram64_left.bind (run row12112Orientation.signs 2 0x72838632)) = box12112_28_gram65_run0 := by decide +kernel

private theorem box12112_28_gram65_run : box12112_28_gram64_left.bind (run row12112Orientation.signs 2 0x72838632) = box12112_28_gram65_run0 :=
  box12112_28_gram65_run0_eq

private def box12112_28_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram65_run0 0 0 2 8 (-91190858566900) false).map Grid.toRows)
private def box12112_28_gram65_left : Option (Grid 12) := box12112_28_gram65_leftRows.map Grid.ofRows
private theorem box12112_28_gram65_left_eq : splitChild? row12112Orientation.signs box12112_28_gram65_run0 0 0 2 8 (-91190858566900) false = box12112_28_gram65_left := by decide +kernel

private def box12112_28_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram65_run0 0 0 2 8 (-91190858566900) true).map Grid.toRows)
private def box12112_28_gram65_right : Option (Grid 12) := box12112_28_gram65_rightRows.map Grid.ofRows
private theorem box12112_28_gram65_right_eq : splitChild? row12112Orientation.signs box12112_28_gram65_run0 0 0 2 8 (-91190858566900) true = box12112_28_gram65_right := by decide +kernel

private def box12112_28_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram65_left.bind (run row12112Orientation.signs 9 0x729692869285956292717683728365828632))).map Grid.toRows)
private def box12112_28_gram66_run0 : Option (Grid 12) := box12112_28_gram66_run0Rows.map Grid.ofRows
private theorem box12112_28_gram66_run0_eq : (box12112_28_gram65_left.bind (run row12112Orientation.signs 9 0x729692869285956292717683728365828632)) = box12112_28_gram66_run0 := by decide +kernel

private theorem box12112_28_gram66_run : box12112_28_gram65_left.bind (run row12112Orientation.signs 9 0x729692869285956292717683728365828632) = box12112_28_gram66_run0 :=
  box12112_28_gram66_run0_eq

def box12112_28_gram66 : Tree 12 := .close 9 0x729692869285956292717683728365828632
private theorem box12112_28_gram66_checked : box12112_28_gram66.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram65_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram66_run (by decide +kernel)

private def box12112_28_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram65_right.bind (run row12112Orientation.signs 1 0x9286))).map Grid.toRows)
private def box12112_28_gram67_run0 : Option (Grid 12) := box12112_28_gram67_run0Rows.map Grid.ofRows
private theorem box12112_28_gram67_run0_eq : (box12112_28_gram65_right.bind (run row12112Orientation.signs 1 0x9286)) = box12112_28_gram67_run0 := by decide +kernel

private theorem box12112_28_gram67_run : box12112_28_gram65_right.bind (run row12112Orientation.signs 1 0x9286) = box12112_28_gram67_run0 :=
  box12112_28_gram67_run0_eq

private def box12112_28_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram67_run0 0 0 2 3 (89551656454869) false).map Grid.toRows)
private def box12112_28_gram67_left : Option (Grid 12) := box12112_28_gram67_leftRows.map Grid.ofRows
private theorem box12112_28_gram67_left_eq : splitChild? row12112Orientation.signs box12112_28_gram67_run0 0 0 2 3 (89551656454869) false = box12112_28_gram67_left := by decide +kernel

private def box12112_28_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram67_run0 0 0 2 3 (89551656454869) true).map Grid.toRows)
private def box12112_28_gram67_right : Option (Grid 12) := box12112_28_gram67_rightRows.map Grid.ofRows
private theorem box12112_28_gram67_right_eq : splitChild? row12112Orientation.signs box12112_28_gram67_run0 0 0 2 3 (89551656454869) true = box12112_28_gram67_right := by decide +kernel

private def box12112_28_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram67_left.bind (run row12112Orientation.signs 9 0x829686328296927172837183918281322130))).map Grid.toRows)
private def box12112_28_gram68_run0 : Option (Grid 12) := box12112_28_gram68_run0Rows.map Grid.ofRows
private theorem box12112_28_gram68_run0_eq : (box12112_28_gram67_left.bind (run row12112Orientation.signs 9 0x829686328296927172837183918281322130)) = box12112_28_gram68_run0 := by decide +kernel

private theorem box12112_28_gram68_run : box12112_28_gram67_left.bind (run row12112Orientation.signs 9 0x829686328296927172837183918281322130) = box12112_28_gram68_run0 :=
  box12112_28_gram68_run0_eq

def box12112_28_gram68 : Tree 12 := .close 9 0x829686328296927172837183918281322130
private theorem box12112_28_gram68_checked : box12112_28_gram68.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram67_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram68_run (by decide +kernel)

private def box12112_28_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram67_right.bind (run row12112Orientation.signs 11 0x92769285768372837263956286326532927121306320))).map Grid.toRows)
private def box12112_28_gram69_run0 : Option (Grid 12) := box12112_28_gram69_run0Rows.map Grid.ofRows
private theorem box12112_28_gram69_run0_eq : (box12112_28_gram67_right.bind (run row12112Orientation.signs 11 0x92769285768372837263956286326532927121306320)) = box12112_28_gram69_run0 := by decide +kernel

private theorem box12112_28_gram69_run : box12112_28_gram67_right.bind (run row12112Orientation.signs 11 0x92769285768372837263956286326532927121306320) = box12112_28_gram69_run0 :=
  box12112_28_gram69_run0_eq

def box12112_28_gram69 : Tree 12 := .close 11 0x92769285768372837263956286326532927121306320
private theorem box12112_28_gram69_checked : box12112_28_gram69.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram67_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram69_run (by decide +kernel)

def box12112_28_gram67 : Tree 12 := .split 1 0x9286 2 3 (89551656454869) box12112_28_gram68 box12112_28_gram69
private theorem box12112_28_gram67_checked : box12112_28_gram67.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram65_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram67_run box12112_28_gram67_left_eq box12112_28_gram67_right_eq box12112_28_gram68_checked box12112_28_gram69_checked

def box12112_28_gram65 : Tree 12 := .split 2 0x72838632 2 8 (-91190858566900) box12112_28_gram66 box12112_28_gram67
private theorem box12112_28_gram65_checked : box12112_28_gram65.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram64_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram65_run box12112_28_gram65_left_eq box12112_28_gram65_right_eq box12112_28_gram66_checked box12112_28_gram67_checked

private def box12112_28_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram64_right.bind (run row12112Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12112_28_gram70_run0 : Option (Grid 12) := box12112_28_gram70_run0Rows.map Grid.ofRows
private theorem box12112_28_gram70_run0_eq : (box12112_28_gram64_right.bind (run row12112Orientation.signs 1 0x4285)) = box12112_28_gram70_run0 := by decide +kernel

private theorem box12112_28_gram70_run : box12112_28_gram64_right.bind (run row12112Orientation.signs 1 0x4285) = box12112_28_gram70_run0 :=
  box12112_28_gram70_run0_eq

private def box12112_28_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram70_run0 0 0 2 8 (-49582527694774) false).map Grid.toRows)
private def box12112_28_gram70_left : Option (Grid 12) := box12112_28_gram70_leftRows.map Grid.ofRows
private theorem box12112_28_gram70_left_eq : splitChild? row12112Orientation.signs box12112_28_gram70_run0 0 0 2 8 (-49582527694774) false = box12112_28_gram70_left := by decide +kernel

private def box12112_28_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram70_run0 0 0 2 8 (-49582527694774) true).map Grid.toRows)
private def box12112_28_gram70_right : Option (Grid 12) := box12112_28_gram70_rightRows.map Grid.ofRows
private theorem box12112_28_gram70_right_eq : splitChild? row12112Orientation.signs box12112_28_gram70_run0 0 0 2 8 (-49582527694774) true = box12112_28_gram70_right := by decide +kernel

private theorem box12112_28_gram71_run : box12112_28_gram70_left.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram70_left :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram70_left

private def box12112_28_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram70_left 0 0 2 3 (89551656454869) false).map Grid.toRows)
private def box12112_28_gram71_left : Option (Grid 12) := box12112_28_gram71_leftRows.map Grid.ofRows
private theorem box12112_28_gram71_left_eq : splitChild? row12112Orientation.signs box12112_28_gram70_left 0 0 2 3 (89551656454869) false = box12112_28_gram71_left := by decide +kernel

private def box12112_28_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram70_left 0 0 2 3 (89551656454869) true).map Grid.toRows)
private def box12112_28_gram71_right : Option (Grid 12) := box12112_28_gram71_rightRows.map Grid.ofRows
private theorem box12112_28_gram71_right_eq : splitChild? row12112Orientation.signs box12112_28_gram70_left 0 0 2 3 (89551656454869) true = box12112_28_gram71_right := by decide +kernel

private def box12112_28_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram71_left.bind (run row12112Orientation.signs 10 0x8421428042304210845381328032403143212130))).map Grid.toRows)
private def box12112_28_gram72_run0 : Option (Grid 12) := box12112_28_gram72_run0Rows.map Grid.ofRows
private theorem box12112_28_gram72_run0_eq : (box12112_28_gram71_left.bind (run row12112Orientation.signs 10 0x8421428042304210845381328032403143212130)) = box12112_28_gram72_run0 := by decide +kernel

private theorem box12112_28_gram72_run : box12112_28_gram71_left.bind (run row12112Orientation.signs 10 0x8421428042304210845381328032403143212130) = box12112_28_gram72_run0 :=
  box12112_28_gram72_run0_eq

def box12112_28_gram72 : Tree 12 := .close 10 0x8421428042304210845381328032403143212130
private theorem box12112_28_gram72_checked : box12112_28_gram72.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram71_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram72_run (by decide +kernel)

private def box12112_28_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram71_right.bind (run row12112Orientation.signs 9 0x843184214321326042108132603221306320))).map Grid.toRows)
private def box12112_28_gram73_run0 : Option (Grid 12) := box12112_28_gram73_run0Rows.map Grid.ofRows
private theorem box12112_28_gram73_run0_eq : (box12112_28_gram71_right.bind (run row12112Orientation.signs 9 0x843184214321326042108132603221306320)) = box12112_28_gram73_run0 := by decide +kernel

private theorem box12112_28_gram73_run : box12112_28_gram71_right.bind (run row12112Orientation.signs 9 0x843184214321326042108132603221306320) = box12112_28_gram73_run0 :=
  box12112_28_gram73_run0_eq

def box12112_28_gram73 : Tree 12 := .close 9 0x843184214321326042108132603221306320
private theorem box12112_28_gram73_checked : box12112_28_gram73.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram71_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram73_run (by decide +kernel)

def box12112_28_gram71 : Tree 12 := .split 0 0x0 2 3 (89551656454869) box12112_28_gram72 box12112_28_gram73
private theorem box12112_28_gram71_checked : box12112_28_gram71.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram70_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram71_run box12112_28_gram71_left_eq box12112_28_gram71_right_eq box12112_28_gram72_checked box12112_28_gram73_checked

private def box12112_28_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram70_right.bind (run row12112Orientation.signs 7 0x8041843184214321402142858132))).map Grid.toRows)
private def box12112_28_gram74_run0 : Option (Grid 12) := box12112_28_gram74_run0Rows.map Grid.ofRows
private theorem box12112_28_gram74_run0_eq : (box12112_28_gram70_right.bind (run row12112Orientation.signs 7 0x8041843184214321402142858132)) = box12112_28_gram74_run0 := by decide +kernel

private theorem box12112_28_gram74_run : box12112_28_gram70_right.bind (run row12112Orientation.signs 7 0x8041843184214321402142858132) = box12112_28_gram74_run0 :=
  box12112_28_gram74_run0_eq

def box12112_28_gram74 : Tree 12 := .close 7 0x8041843184214321402142858132
private theorem box12112_28_gram74_checked : box12112_28_gram74.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram70_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram74_run (by decide +kernel)

def box12112_28_gram70 : Tree 12 := .split 1 0x4285 2 8 (-49582527694774) box12112_28_gram71 box12112_28_gram74
private theorem box12112_28_gram70_checked : box12112_28_gram70.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram64_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram70_run box12112_28_gram70_left_eq box12112_28_gram70_right_eq box12112_28_gram71_checked box12112_28_gram74_checked

def box12112_28_gram64 : Tree 12 := .split 10 0x2130421032602130653260323260726360326320 2 8 (-70386693130837) box12112_28_gram65 box12112_28_gram70
private theorem box12112_28_gram64_checked : box12112_28_gram64.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram24_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram64_run box12112_28_gram64_left_eq box12112_28_gram64_right_eq box12112_28_gram65_checked box12112_28_gram70_checked

def box12112_28_gram24 : Tree 12 := .split 1 0x7263 2 3 (70882982715365) box12112_28_gram25 box12112_28_gram64
private theorem box12112_28_gram24_checked : box12112_28_gram24.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram20_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram24_run box12112_28_gram24_left_eq box12112_28_gram24_right_eq box12112_28_gram25_checked box12112_28_gram64_checked

def box12112_28_gram20 : Tree 12 := .split 0 0x0 3 6 (-120186121858959) box12112_28_gram21 box12112_28_gram24
private theorem box12112_28_gram20_checked : box12112_28_gram20.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram2_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram20_run box12112_28_gram20_left_eq box12112_28_gram20_right_eq box12112_28_gram21_checked box12112_28_gram24_checked

def box12112_28_gram2 : Tree 12 := .split 3 0x326060323260 2 8 (-111995024002963) box12112_28_gram3 box12112_28_gram20
theorem box12112_28_gram2_checked : box12112_28_gram2.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram2_run box12112_28_gram2_left_eq box12112_28_gram2_right_eq box12112_28_gram3_checked box12112_28_gram20_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
