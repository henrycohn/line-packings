module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.Bounds

/-! # Gram checks for row 12112 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_22_gram295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram217_right.bind (run row12112Orientation.signs 2 0x72832130))).map Grid.toRows)
private def box12112_22_gram295_run0 : Option (Grid 12) := box12112_22_gram295_run0Rows.map Grid.ofRows
private theorem box12112_22_gram295_run0_eq : (box12112_22_gram217_right.bind (run row12112Orientation.signs 2 0x72832130)) = box12112_22_gram295_run0 := by decide +kernel

private theorem box12112_22_gram295_run : box12112_22_gram217_right.bind (run row12112Orientation.signs 2 0x72832130) = box12112_22_gram295_run0 :=
  box12112_22_gram295_run0_eq

private def box12112_22_gram295_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram295_run0 0 0 3 6 (-5278847594277) false).map Grid.toRows)
private def box12112_22_gram295_left : Option (Grid 12) := box12112_22_gram295_leftRows.map Grid.ofRows
private theorem box12112_22_gram295_left_eq : splitChild? row12112Orientation.signs box12112_22_gram295_run0 0 0 3 6 (-5278847594277) false = box12112_22_gram295_left := by decide +kernel

private def box12112_22_gram295_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram295_run0 0 0 3 6 (-5278847594277) true).map Grid.toRows)
private def box12112_22_gram295_right : Option (Grid 12) := box12112_22_gram295_rightRows.map Grid.ofRows
private theorem box12112_22_gram295_right_eq : splitChild? row12112Orientation.signs box12112_22_gram295_run0 0 0 3 6 (-5278847594277) true = box12112_22_gram295_right := by decide +kernel

private def box12112_22_gram296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram295_left.bind (run row12112Orientation.signs 9 0x936251329271512086737263506365326032))).map Grid.toRows)
private def box12112_22_gram296_run0 : Option (Grid 12) := box12112_22_gram296_run0Rows.map Grid.ofRows
private theorem box12112_22_gram296_run0_eq : (box12112_22_gram295_left.bind (run row12112Orientation.signs 9 0x936251329271512086737263506365326032)) = box12112_22_gram296_run0 := by decide +kernel

private theorem box12112_22_gram296_run : box12112_22_gram295_left.bind (run row12112Orientation.signs 9 0x936251329271512086737263506365326032) = box12112_22_gram296_run0 :=
  box12112_22_gram296_run0_eq

private def box12112_22_gram296_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram296_run0 0 0 2 8 (-139583736444562) false).map Grid.toRows)
private def box12112_22_gram296_left : Option (Grid 12) := box12112_22_gram296_leftRows.map Grid.ofRows
private theorem box12112_22_gram296_left_eq : splitChild? row12112Orientation.signs box12112_22_gram296_run0 0 0 2 8 (-139583736444562) false = box12112_22_gram296_left := by decide +kernel

private def box12112_22_gram296_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram296_run0 0 0 2 8 (-139583736444562) true).map Grid.toRows)
private def box12112_22_gram296_right : Option (Grid 12) := box12112_22_gram296_rightRows.map Grid.ofRows
private theorem box12112_22_gram296_right_eq : splitChild? row12112Orientation.signs box12112_22_gram296_run0 0 0 2 8 (-139583736444562) true = box12112_22_gram296_right := by decide +kernel

private def box12112_22_gram297_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram296_left.bind (run row12112Orientation.signs 16 0x8296863292712130329882967285918393629271752192867283918386328132))).map Grid.toRows)
private def box12112_22_gram297_run0 : Option (Grid 12) := box12112_22_gram297_run0Rows.map Grid.ofRows
private theorem box12112_22_gram297_run0_eq : (box12112_22_gram296_left.bind (run row12112Orientation.signs 16 0x8296863292712130329882967285918393629271752192867283918386328132)) = box12112_22_gram297_run0 := by decide +kernel

private theorem box12112_22_gram297_run : box12112_22_gram296_left.bind (run row12112Orientation.signs 16 0x8296863292712130329882967285918393629271752192867283918386328132) = box12112_22_gram297_run0 :=
  box12112_22_gram297_run0_eq

def box12112_22_gram297 : Tree 12 := .close 16 0x8296863292712130329882967285918393629271752192867283918386328132
private theorem box12112_22_gram297_checked : box12112_22_gram297.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram296_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram297_run (by decide +kernel)

private theorem box12112_22_gram298_run : box12112_22_gram296_right.bind (run row12112Orientation.signs 0 0x0) = box12112_22_gram296_right :=
  run_from_zero row12112Orientation.signs 0 box12112_22_gram296_right

private def box12112_22_gram298_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram296_right 0 0 2 3 (64717047700981) false).map Grid.toRows)
private def box12112_22_gram298_left : Option (Grid 12) := box12112_22_gram298_leftRows.map Grid.ofRows
private theorem box12112_22_gram298_left_eq : splitChild? row12112Orientation.signs box12112_22_gram296_right 0 0 2 3 (64717047700981) false = box12112_22_gram298_left := by decide +kernel

private def box12112_22_gram298_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram296_right 0 0 2 3 (64717047700981) true).map Grid.toRows)
private def box12112_22_gram298_right : Option (Grid 12) := box12112_22_gram298_rightRows.map Grid.ofRows
private theorem box12112_22_gram298_right_eq : splitChild? row12112Orientation.signs box12112_22_gram296_right 0 0 2 3 (64717047700981) true = box12112_22_gram298_right := by decide +kernel

private def box12112_22_gram299_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram298_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_22_gram299_run0 : Option (Grid 12) := box12112_22_gram299_run0Rows.map Grid.ofRows
private theorem box12112_22_gram299_run0_eq : (box12112_22_gram298_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_22_gram299_run0 := by decide +kernel

private theorem box12112_22_gram299_run : box12112_22_gram298_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_22_gram299_run0 :=
  box12112_22_gram299_run0_eq

private def box12112_22_gram299_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram299_run0 0 0 3 6 (-17129694464417) false).map Grid.toRows)
private def box12112_22_gram299_left : Option (Grid 12) := box12112_22_gram299_leftRows.map Grid.ofRows
private theorem box12112_22_gram299_left_eq : splitChild? row12112Orientation.signs box12112_22_gram299_run0 0 0 3 6 (-17129694464417) false = box12112_22_gram299_left := by decide +kernel

private def box12112_22_gram299_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram299_run0 0 0 3 6 (-17129694464417) true).map Grid.toRows)
private def box12112_22_gram299_right : Option (Grid 12) := box12112_22_gram299_rightRows.map Grid.ofRows
private theorem box12112_22_gram299_right_eq : splitChild? row12112Orientation.signs box12112_22_gram299_run0 0 0 3 6 (-17129694464417) true = box12112_22_gram299_right := by decide +kernel

private def box12112_22_gram300_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram299_left.bind (run row12112Orientation.signs 7 0x8673726393629062653261326032))).map Grid.toRows)
private def box12112_22_gram300_run0 : Option (Grid 12) := box12112_22_gram300_run0Rows.map Grid.ofRows
private theorem box12112_22_gram300_run0_eq : (box12112_22_gram299_left.bind (run row12112Orientation.signs 7 0x8673726393629062653261326032)) = box12112_22_gram300_run0 := by decide +kernel

private theorem box12112_22_gram300_run : box12112_22_gram299_left.bind (run row12112Orientation.signs 7 0x8673726393629062653261326032) = box12112_22_gram300_run0 :=
  box12112_22_gram300_run0_eq

private def box12112_22_gram300_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram300_run0 0 0 2 8 (-128174959840616) false).map Grid.toRows)
private def box12112_22_gram300_left : Option (Grid 12) := box12112_22_gram300_leftRows.map Grid.ofRows
private theorem box12112_22_gram300_left_eq : splitChild? row12112Orientation.signs box12112_22_gram300_run0 0 0 2 8 (-128174959840616) false = box12112_22_gram300_left := by decide +kernel

private def box12112_22_gram300_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram300_run0 0 0 2 8 (-128174959840616) true).map Grid.toRows)
private def box12112_22_gram300_right : Option (Grid 12) := box12112_22_gram300_rightRows.map Grid.ofRows
private theorem box12112_22_gram300_right_eq : splitChild? row12112Orientation.signs box12112_22_gram300_run0 0 0 2 8 (-128174959840616) true = box12112_22_gram300_right := by decide +kernel

private def box12112_22_gram301_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram300_left.bind (run row12112Orientation.signs 30 0x619881969183816393629271869092869065806386929582713292719071928672859183706386929362927175219286768372839183508286328132))).map Grid.toRows)
private def box12112_22_gram301_run0 : Option (Grid 12) := box12112_22_gram301_run0Rows.map Grid.ofRows
private theorem box12112_22_gram301_run0_eq : (box12112_22_gram300_left.bind (run row12112Orientation.signs 30 0x619881969183816393629271869092869065806386929582713292719071928672859183706386929362927175219286768372839183508286328132)) = box12112_22_gram301_run0 := by decide +kernel

private theorem box12112_22_gram301_run : box12112_22_gram300_left.bind (run row12112Orientation.signs 30 0x619881969183816393629271869092869065806386929582713292719071928672859183706386929362927175219286768372839183508286328132) = box12112_22_gram301_run0 :=
  box12112_22_gram301_run0_eq

def box12112_22_gram301 : Tree 12 := .close 30 0x619881969183816393629271869092869065806386929582713292719071928672859183706386929362927175219286768372839183508286328132
private theorem box12112_22_gram301_checked : box12112_22_gram301.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram300_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram301_run (by decide +kernel)

private def box12112_22_gram302_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram300_right.bind (run row12112Orientation.signs 32 0x846242818461864186908490648042104296928690868063408186906480849190718690906591839582936281329271907192868163806386326532713270325032728391835382508286528132))).map Grid.toRows)
private def box12112_22_gram302_run0 : Option (Grid 12) := box12112_22_gram302_run0Rows.map Grid.ofRows
private theorem box12112_22_gram302_run0_eq : (box12112_22_gram300_right.bind (run row12112Orientation.signs 32 0x846242818461864186908490648042104296928690868063408186906480849190718690906591839582936281329271907192868163806386326532713270325032728391835382508286528132)) = box12112_22_gram302_run0 := by decide +kernel

private def box12112_22_gram302_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram302_run0.bind (run row12112Orientation.signs 7 0x8462428184618641869084906480))).map Grid.toRows)
private def box12112_22_gram302_run32 : Option (Grid 12) := box12112_22_gram302_run32Rows.map Grid.ofRows
private theorem box12112_22_gram302_run32_eq : (box12112_22_gram302_run0.bind (run row12112Orientation.signs 7 0x8462428184618641869084906480)) = box12112_22_gram302_run32 := by decide +kernel

private theorem box12112_22_gram302_run : box12112_22_gram300_right.bind (run row12112Orientation.signs 39 0x846242818461864186908490648042104296928690868063408186906480849190718690906591839582936281329271907192868163806386326532713270325032728391835382508286528132) = box12112_22_gram302_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0x846242818461864186908490648042104296928690868063408186906480849190718690906591839582936281329271907192868163806386326532713270325032728391835382508286528132 box12112_22_gram302_run0_eq (box12112_22_gram302_run32_eq)

def box12112_22_gram302 : Tree 12 := .close 39 0x846242818461864186908490648042104296928690868063408186906480849190718690906591839582936281329271907192868163806386326532713270325032728391835382508286528132
private theorem box12112_22_gram302_checked : box12112_22_gram302.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram300_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram302_run (by decide +kernel)

def box12112_22_gram300 : Tree 12 := .split 7 0x8673726393629062653261326032 2 8 (-128174959840616) box12112_22_gram301 box12112_22_gram302
private theorem box12112_22_gram300_checked : box12112_22_gram300.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram299_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram300_run box12112_22_gram300_left_eq box12112_22_gram300_right_eq box12112_22_gram301_checked box12112_22_gram302_checked

private def box12112_22_gram303_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram299_right.bind (run row12112Orientation.signs 5 0xb2639062653261326032))).map Grid.toRows)
private def box12112_22_gram303_run0 : Option (Grid 12) := box12112_22_gram303_run0Rows.map Grid.ofRows
private theorem box12112_22_gram303_run0_eq : (box12112_22_gram299_right.bind (run row12112Orientation.signs 5 0xb2639062653261326032)) = box12112_22_gram303_run0 := by decide +kernel

private theorem box12112_22_gram303_run : box12112_22_gram299_right.bind (run row12112Orientation.signs 5 0xb2639062653261326032) = box12112_22_gram303_run0 :=
  box12112_22_gram303_run0_eq

private def box12112_22_gram303_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram303_run0 0 0 2 8 (-128174959840616) false).map Grid.toRows)
private def box12112_22_gram303_left : Option (Grid 12) := box12112_22_gram303_leftRows.map Grid.ofRows
private theorem box12112_22_gram303_left_eq : splitChild? row12112Orientation.signs box12112_22_gram303_run0 0 0 2 8 (-128174959840616) false = box12112_22_gram303_left := by decide +kernel

private def box12112_22_gram303_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram303_run0 0 0 2 8 (-128174959840616) true).map Grid.toRows)
private def box12112_22_gram303_right : Option (Grid 12) := box12112_22_gram303_rightRows.map Grid.ofRows
private theorem box12112_22_gram303_right_eq : splitChild? row12112Orientation.signs box12112_22_gram303_run0 0 0 2 8 (-128174959840616) true = box12112_22_gram303_right := by decide +kernel

private def box12112_22_gram304_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram303_left.bind (run row12112Orientation.signs 11 0x71327285753272857063752176837283918386328132))).map Grid.toRows)
private def box12112_22_gram304_run0 : Option (Grid 12) := box12112_22_gram304_run0Rows.map Grid.ofRows
private theorem box12112_22_gram304_run0_eq : (box12112_22_gram303_left.bind (run row12112Orientation.signs 11 0x71327285753272857063752176837283918386328132)) = box12112_22_gram304_run0 := by decide +kernel

private theorem box12112_22_gram304_run : box12112_22_gram303_left.bind (run row12112Orientation.signs 11 0x71327285753272857063752176837283918386328132) = box12112_22_gram304_run0 :=
  box12112_22_gram304_run0_eq

private def box12112_22_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram304_run0 0 0 2 3 (58180201485000) false).map Grid.toRows)
private def box12112_22_gram304_left : Option (Grid 12) := box12112_22_gram304_leftRows.map Grid.ofRows
private theorem box12112_22_gram304_left_eq : splitChild? row12112Orientation.signs box12112_22_gram304_run0 0 0 2 3 (58180201485000) false = box12112_22_gram304_left := by decide +kernel

private def box12112_22_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram304_run0 0 0 2 3 (58180201485000) true).map Grid.toRows)
private def box12112_22_gram304_right : Option (Grid 12) := box12112_22_gram304_rightRows.map Grid.ofRows
private theorem box12112_22_gram304_right_eq : splitChild? row12112Orientation.signs box12112_22_gram304_run0 0 0 2 3 (58180201485000) true = box12112_22_gram304_right := by decide +kernel

private def box12112_22_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram304_left.bind (run row12112Orientation.signs 24 0x849184618690619881969086918393629062869092869062865281528052863265326132513260325032927190712130))).map Grid.toRows)
private def box12112_22_gram305_run0 : Option (Grid 12) := box12112_22_gram305_run0Rows.map Grid.ofRows
private theorem box12112_22_gram305_run0_eq : (box12112_22_gram304_left.bind (run row12112Orientation.signs 24 0x849184618690619881969086918393629062869092869062865281528052863265326132513260325032927190712130)) = box12112_22_gram305_run0 := by decide +kernel

private theorem box12112_22_gram305_run : box12112_22_gram304_left.bind (run row12112Orientation.signs 24 0x849184618690619881969086918393629062869092869062865281528052863265326132513260325032927190712130) = box12112_22_gram305_run0 :=
  box12112_22_gram305_run0_eq

def box12112_22_gram305 : Tree 12 := .close 24 0x849184618690619881969086918393629062869092869062865281528052863265326132513260325032927190712130
private theorem box12112_22_gram305_checked : box12112_22_gram305.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram304_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram305_run (by decide +kernel)

private def box12112_22_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram304_right.bind (run row12112Orientation.signs 6 0x829692868652863292712130))).map Grid.toRows)
private def box12112_22_gram306_run0 : Option (Grid 12) := box12112_22_gram306_run0Rows.map Grid.ofRows
private theorem box12112_22_gram306_run0_eq : (box12112_22_gram304_right.bind (run row12112Orientation.signs 6 0x829692868652863292712130)) = box12112_22_gram306_run0 := by decide +kernel

private theorem box12112_22_gram306_run : box12112_22_gram304_right.bind (run row12112Orientation.signs 6 0x829692868652863292712130) = box12112_22_gram306_run0 :=
  box12112_22_gram306_run0_eq

def box12112_22_gram306 : Tree 12 := .close 6 0x829692868652863292712130
private theorem box12112_22_gram306_checked : box12112_22_gram306.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram304_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram306_run (by decide +kernel)

def box12112_22_gram304 : Tree 12 := .split 11 0x71327285753272857063752176837283918386328132 2 3 (58180201485000) box12112_22_gram305 box12112_22_gram306
private theorem box12112_22_gram304_checked : box12112_22_gram304.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram303_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram304_run box12112_22_gram304_left_eq box12112_22_gram304_right_eq box12112_22_gram305_checked box12112_22_gram306_checked

private def box12112_22_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram303_right.bind (run row12112Orientation.signs 32 0xa152a2b1a251a15051baa0b821b7a8b5b1a5b873b863b563b263b063b372b172713272b1b321b1a5b563b263b372b172a1949183b263b372936292719286b276b1657683a05286326532713251325032728391835382508286528132))).map Grid.toRows)
private def box12112_22_gram307_run0 : Option (Grid 12) := box12112_22_gram307_run0Rows.map Grid.ofRows
private theorem box12112_22_gram307_run0_eq : (box12112_22_gram303_right.bind (run row12112Orientation.signs 32 0xa152a2b1a251a15051baa0b821b7a8b5b1a5b873b863b563b263b063b372b172713272b1b321b1a5b563b263b372b172a1949183b263b372936292719286b276b1657683a05286326532713251325032728391835382508286528132)) = box12112_22_gram307_run0 := by decide +kernel

private def box12112_22_gram307_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram307_run0.bind (run row12112Orientation.signs 14 0xa152a2b1a251a15051baa0b821b7a8b5b1a5b873b863b563b263b063))).map Grid.toRows)
private def box12112_22_gram307_run32 : Option (Grid 12) := box12112_22_gram307_run32Rows.map Grid.ofRows
private theorem box12112_22_gram307_run32_eq : (box12112_22_gram307_run0.bind (run row12112Orientation.signs 14 0xa152a2b1a251a15051baa0b821b7a8b5b1a5b873b863b563b263b063)) = box12112_22_gram307_run32 := by decide +kernel

private theorem box12112_22_gram307_run : box12112_22_gram303_right.bind (run row12112Orientation.signs 46 0xa152a2b1a251a15051baa0b821b7a8b5b1a5b873b863b563b263b063b372b172713272b1b321b1a5b563b263b372b172a1949183b263b372936292719286b276b1657683a05286326532713251325032728391835382508286528132) = box12112_22_gram307_run32 :=
  run_from_eq row12112Orientation.signs 32 14 0xa152a2b1a251a15051baa0b821b7a8b5b1a5b873b863b563b263b063b372b172713272b1b321b1a5b563b263b372b172a1949183b263b372936292719286b276b1657683a05286326532713251325032728391835382508286528132 box12112_22_gram307_run0_eq (box12112_22_gram307_run32_eq)

def box12112_22_gram307 : Tree 12 := .close 46 0xa152a2b1a251a15051baa0b821b7a8b5b1a5b873b863b563b263b063b372b172713272b1b321b1a5b563b263b372b172a1949183b263b372936292719286b276b1657683a05286326532713251325032728391835382508286528132
private theorem box12112_22_gram307_checked : box12112_22_gram307.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram303_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram307_run (by decide +kernel)

def box12112_22_gram303 : Tree 12 := .split 5 0xb2639062653261326032 2 8 (-128174959840616) box12112_22_gram304 box12112_22_gram307
private theorem box12112_22_gram303_checked : box12112_22_gram303.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram299_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram303_run box12112_22_gram303_left_eq box12112_22_gram303_right_eq box12112_22_gram304_checked box12112_22_gram307_checked

def box12112_22_gram299 : Tree 12 := .split 1 0x2130 3 6 (-17129694464417) box12112_22_gram300 box12112_22_gram303
private theorem box12112_22_gram299_checked : box12112_22_gram299.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram298_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram299_run box12112_22_gram299_left_eq box12112_22_gram299_right_eq box12112_22_gram300_checked box12112_22_gram303_checked

private def box12112_22_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram298_right.bind (run row12112Orientation.signs 6 0x927172839183863281322130))).map Grid.toRows)
private def box12112_22_gram308_run0 : Option (Grid 12) := box12112_22_gram308_run0Rows.map Grid.ofRows
private theorem box12112_22_gram308_run0_eq : (box12112_22_gram298_right.bind (run row12112Orientation.signs 6 0x927172839183863281322130)) = box12112_22_gram308_run0 := by decide +kernel

private theorem box12112_22_gram308_run : box12112_22_gram298_right.bind (run row12112Orientation.signs 6 0x927172839183863281322130) = box12112_22_gram308_run0 :=
  box12112_22_gram308_run0_eq

private def box12112_22_gram308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram308_run0 0 0 3 6 (-17129694464417) false).map Grid.toRows)
private def box12112_22_gram308_left : Option (Grid 12) := box12112_22_gram308_leftRows.map Grid.ofRows
private theorem box12112_22_gram308_left_eq : splitChild? row12112Orientation.signs box12112_22_gram308_run0 0 0 3 6 (-17129694464417) false = box12112_22_gram308_left := by decide +kernel

private def box12112_22_gram308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram308_run0 0 0 3 6 (-17129694464417) true).map Grid.toRows)
private def box12112_22_gram308_right : Option (Grid 12) := box12112_22_gram308_rightRows.map Grid.ofRows
private theorem box12112_22_gram308_right_eq : splitChild? row12112Orientation.signs box12112_22_gram308_run0 0 0 3 6 (-17129694464417) true = box12112_22_gram308_right := by decide +kernel

private def box12112_22_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram308_left.bind (run row12112Orientation.signs 8 0x98628632927182969286867372638632))).map Grid.toRows)
private def box12112_22_gram309_run0 : Option (Grid 12) := box12112_22_gram309_run0Rows.map Grid.ofRows
private theorem box12112_22_gram309_run0_eq : (box12112_22_gram308_left.bind (run row12112Orientation.signs 8 0x98628632927182969286867372638632)) = box12112_22_gram309_run0 := by decide +kernel

private theorem box12112_22_gram309_run : box12112_22_gram308_left.bind (run row12112Orientation.signs 8 0x98628632927182969286867372638632) = box12112_22_gram309_run0 :=
  box12112_22_gram309_run0_eq

def box12112_22_gram309 : Tree 12 := .close 8 0x98628632927182969286867372638632
private theorem box12112_22_gram309_checked : box12112_22_gram309.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram308_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram309_run (by decide +kernel)

private def box12112_22_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram308_right.bind (run row12112Orientation.signs 1 0x7683))).map Grid.toRows)
private def box12112_22_gram310_run0 : Option (Grid 12) := box12112_22_gram310_run0Rows.map Grid.ofRows
private theorem box12112_22_gram310_run0_eq : (box12112_22_gram308_right.bind (run row12112Orientation.signs 1 0x7683)) = box12112_22_gram310_run0 := by decide +kernel

private theorem box12112_22_gram310_run : box12112_22_gram308_right.bind (run row12112Orientation.signs 1 0x7683) = box12112_22_gram310_run0 :=
  box12112_22_gram310_run0_eq

private def box12112_22_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram310_run0 0 0 2 8 (-128174959840616) false).map Grid.toRows)
private def box12112_22_gram310_left : Option (Grid 12) := box12112_22_gram310_leftRows.map Grid.ofRows
private theorem box12112_22_gram310_left_eq : splitChild? row12112Orientation.signs box12112_22_gram310_run0 0 0 2 8 (-128174959840616) false = box12112_22_gram310_left := by decide +kernel

private def box12112_22_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram310_run0 0 0 2 8 (-128174959840616) true).map Grid.toRows)
private def box12112_22_gram310_right : Option (Grid 12) := box12112_22_gram310_rightRows.map Grid.ofRows
private theorem box12112_22_gram310_right_eq : splitChild? row12112Orientation.signs box12112_22_gram310_run0 0 0 2 8 (-128174959840616) true = box12112_22_gram310_right := by decide +kernel

private def box12112_22_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram310_left.bind (run row12112Orientation.signs 2 0x82968632))).map Grid.toRows)
private def box12112_22_gram311_run0 : Option (Grid 12) := box12112_22_gram311_run0Rows.map Grid.ofRows
private theorem box12112_22_gram311_run0_eq : (box12112_22_gram310_left.bind (run row12112Orientation.signs 2 0x82968632)) = box12112_22_gram311_run0 := by decide +kernel

private theorem box12112_22_gram311_run : box12112_22_gram310_left.bind (run row12112Orientation.signs 2 0x82968632) = box12112_22_gram311_run0 :=
  box12112_22_gram311_run0_eq

def box12112_22_gram311 : Tree 12 := .close 2 0x82968632
private theorem box12112_22_gram311_checked : box12112_22_gram311.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram310_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram311_run (by decide +kernel)

private def box12112_22_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram310_right.bind (run row12112Orientation.signs 2 0x72857521))).map Grid.toRows)
private def box12112_22_gram312_run0 : Option (Grid 12) := box12112_22_gram312_run0Rows.map Grid.ofRows
private theorem box12112_22_gram312_run0_eq : (box12112_22_gram310_right.bind (run row12112Orientation.signs 2 0x72857521)) = box12112_22_gram312_run0 := by decide +kernel

private theorem box12112_22_gram312_run : box12112_22_gram310_right.bind (run row12112Orientation.signs 2 0x72857521) = box12112_22_gram312_run0 :=
  box12112_22_gram312_run0_eq

private def box12112_22_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram312_run0 0 0 2 3 (71253893916962) false).map Grid.toRows)
private def box12112_22_gram312_left : Option (Grid 12) := box12112_22_gram312_leftRows.map Grid.ofRows
private theorem box12112_22_gram312_left_eq : splitChild? row12112Orientation.signs box12112_22_gram312_run0 0 0 2 3 (71253893916962) false = box12112_22_gram312_left := by decide +kernel

private def box12112_22_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram312_run0 0 0 2 3 (71253893916962) true).map Grid.toRows)
private def box12112_22_gram312_right : Option (Grid 12) := box12112_22_gram312_rightRows.map Grid.ofRows
private theorem box12112_22_gram312_right_eq : splitChild? row12112Orientation.signs box12112_22_gram312_run0 0 0 2 3 (71253893916962) true = box12112_22_gram312_right := by decide +kernel

private def box12112_22_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram312_left.bind (run row12112Orientation.signs 20 0x80969062863290719031829692869183718370639362865281528632653281325132603292712130))).map Grid.toRows)
private def box12112_22_gram313_run0 : Option (Grid 12) := box12112_22_gram313_run0Rows.map Grid.ofRows
private theorem box12112_22_gram313_run0_eq : (box12112_22_gram312_left.bind (run row12112Orientation.signs 20 0x80969062863290719031829692869183718370639362865281528632653281325132603292712130)) = box12112_22_gram313_run0 := by decide +kernel

private theorem box12112_22_gram313_run : box12112_22_gram312_left.bind (run row12112Orientation.signs 20 0x80969062863290719031829692869183718370639362865281528632653281325132603292712130) = box12112_22_gram313_run0 :=
  box12112_22_gram313_run0_eq

def box12112_22_gram313 : Tree 12 := .close 20 0x80969062863290719031829692869183718370639362865281528632653281325132603292712130
private theorem box12112_22_gram313_checked : box12112_22_gram313.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram312_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram313_run (by decide +kernel)

private def box12112_22_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram312_right.bind (run row12112Orientation.signs 2 0x82968632))).map Grid.toRows)
private def box12112_22_gram314_run0 : Option (Grid 12) := box12112_22_gram314_run0Rows.map Grid.ofRows
private theorem box12112_22_gram314_run0_eq : (box12112_22_gram312_right.bind (run row12112Orientation.signs 2 0x82968632)) = box12112_22_gram314_run0 := by decide +kernel

private theorem box12112_22_gram314_run : box12112_22_gram312_right.bind (run row12112Orientation.signs 2 0x82968632) = box12112_22_gram314_run0 :=
  box12112_22_gram314_run0_eq

def box12112_22_gram314 : Tree 12 := .close 2 0x82968632
private theorem box12112_22_gram314_checked : box12112_22_gram314.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram312_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram314_run (by decide +kernel)

def box12112_22_gram312 : Tree 12 := .split 2 0x72857521 2 3 (71253893916962) box12112_22_gram313 box12112_22_gram314
private theorem box12112_22_gram312_checked : box12112_22_gram312.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram310_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram312_run box12112_22_gram312_left_eq box12112_22_gram312_right_eq box12112_22_gram313_checked box12112_22_gram314_checked

def box12112_22_gram310 : Tree 12 := .split 1 0x7683 2 8 (-128174959840616) box12112_22_gram311 box12112_22_gram312
private theorem box12112_22_gram310_checked : box12112_22_gram310.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram308_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram310_run box12112_22_gram310_left_eq box12112_22_gram310_right_eq box12112_22_gram311_checked box12112_22_gram312_checked

def box12112_22_gram308 : Tree 12 := .split 6 0x927172839183863281322130 3 6 (-17129694464417) box12112_22_gram309 box12112_22_gram310
private theorem box12112_22_gram308_checked : box12112_22_gram308.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram298_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram308_run box12112_22_gram308_left_eq box12112_22_gram308_right_eq box12112_22_gram309_checked box12112_22_gram310_checked

def box12112_22_gram298 : Tree 12 := .split 0 0x0 2 3 (64717047700981) box12112_22_gram299 box12112_22_gram308
private theorem box12112_22_gram298_checked : box12112_22_gram298.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram296_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram298_run box12112_22_gram298_left_eq box12112_22_gram298_right_eq box12112_22_gram299_checked box12112_22_gram308_checked

def box12112_22_gram296 : Tree 12 := .split 9 0x936251329271512086737263506365326032 2 8 (-139583736444562) box12112_22_gram297 box12112_22_gram298
private theorem box12112_22_gram296_checked : box12112_22_gram296.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram295_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram296_run box12112_22_gram296_left_eq box12112_22_gram296_right_eq box12112_22_gram297_checked box12112_22_gram298_checked

private def box12112_22_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram295_right.bind (run row12112Orientation.signs 5 0x50635162653261326032))).map Grid.toRows)
private def box12112_22_gram315_run0 : Option (Grid 12) := box12112_22_gram315_run0Rows.map Grid.ofRows
private theorem box12112_22_gram315_run0_eq : (box12112_22_gram295_right.bind (run row12112Orientation.signs 5 0x50635162653261326032)) = box12112_22_gram315_run0 := by decide +kernel

private theorem box12112_22_gram315_run : box12112_22_gram295_right.bind (run row12112Orientation.signs 5 0x50635162653261326032) = box12112_22_gram315_run0 :=
  box12112_22_gram315_run0_eq

private def box12112_22_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram315_run0 0 0 2 8 (-139583736444562) false).map Grid.toRows)
private def box12112_22_gram315_left : Option (Grid 12) := box12112_22_gram315_leftRows.map Grid.ofRows
private theorem box12112_22_gram315_left_eq : splitChild? row12112Orientation.signs box12112_22_gram315_run0 0 0 2 8 (-139583736444562) false = box12112_22_gram315_left := by decide +kernel

private def box12112_22_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram315_run0 0 0 2 8 (-139583736444562) true).map Grid.toRows)
private def box12112_22_gram315_right : Option (Grid 12) := box12112_22_gram315_rightRows.map Grid.ofRows
private theorem box12112_22_gram315_right_eq : splitChild? row12112Orientation.signs box12112_22_gram315_run0 0 0 2 8 (-139583736444562) true = box12112_22_gram315_right := by decide +kernel

private def box12112_22_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram315_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_22_gram316_run0 : Option (Grid 12) := box12112_22_gram316_run0Rows.map Grid.ofRows
private theorem box12112_22_gram316_run0_eq : (box12112_22_gram315_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_22_gram316_run0 := by decide +kernel

private theorem box12112_22_gram316_run : box12112_22_gram315_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_22_gram316_run0 :=
  box12112_22_gram316_run0_eq

private def box12112_22_gram316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram316_run0 0 0 2 3 (64717047700981) false).map Grid.toRows)
private def box12112_22_gram316_left : Option (Grid 12) := box12112_22_gram316_leftRows.map Grid.ofRows
private theorem box12112_22_gram316_left_eq : splitChild? row12112Orientation.signs box12112_22_gram316_run0 0 0 2 3 (64717047700981) false = box12112_22_gram316_left := by decide +kernel

private def box12112_22_gram316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram316_run0 0 0 2 3 (64717047700981) true).map Grid.toRows)
private def box12112_22_gram316_right : Option (Grid 12) := box12112_22_gram316_rightRows.map Grid.ofRows
private theorem box12112_22_gram316_right_eq : splitChild? row12112Orientation.signs box12112_22_gram316_run0 0 0 2 3 (64717047700981) true = box12112_22_gram316_right := by decide +kernel

private def box12112_22_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram316_left.bind (run row12112Orientation.signs 18 0x907170329271728575217283918371839362906281528052863281325132503292712130))).map Grid.toRows)
private def box12112_22_gram317_run0 : Option (Grid 12) := box12112_22_gram317_run0Rows.map Grid.ofRows
private theorem box12112_22_gram317_run0_eq : (box12112_22_gram316_left.bind (run row12112Orientation.signs 18 0x907170329271728575217283918371839362906281528052863281325132503292712130)) = box12112_22_gram317_run0 := by decide +kernel

private theorem box12112_22_gram317_run : box12112_22_gram316_left.bind (run row12112Orientation.signs 18 0x907170329271728575217283918371839362906281528052863281325132503292712130) = box12112_22_gram317_run0 :=
  box12112_22_gram317_run0_eq

private def box12112_22_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram317_run0 0 0 3 6 (6571999275863) false).map Grid.toRows)
private def box12112_22_gram317_left : Option (Grid 12) := box12112_22_gram317_leftRows.map Grid.ofRows
private theorem box12112_22_gram317_left_eq : splitChild? row12112Orientation.signs box12112_22_gram317_run0 0 0 3 6 (6571999275863) false = box12112_22_gram317_left := by decide +kernel

private def box12112_22_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram317_run0 0 0 3 6 (6571999275863) true).map Grid.toRows)
private def box12112_22_gram317_right : Option (Grid 12) := box12112_22_gram317_rightRows.map Grid.ofRows
private theorem box12112_22_gram317_right_eq : splitChild? row12112Orientation.signs box12112_22_gram317_run0 0 0 3 6 (6571999275863) true = box12112_22_gram317_right := by decide +kernel

private def box12112_22_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram317_left.bind (run row12112Orientation.signs 8 0x92868632869082969286867386326032))).map Grid.toRows)
private def box12112_22_gram318_run0 : Option (Grid 12) := box12112_22_gram318_run0Rows.map Grid.ofRows
private theorem box12112_22_gram318_run0_eq : (box12112_22_gram317_left.bind (run row12112Orientation.signs 8 0x92868632869082969286867386326032)) = box12112_22_gram318_run0 := by decide +kernel

private theorem box12112_22_gram318_run : box12112_22_gram317_left.bind (run row12112Orientation.signs 8 0x92868632869082969286867386326032) = box12112_22_gram318_run0 :=
  box12112_22_gram318_run0_eq

def box12112_22_gram318 : Tree 12 := .close 8 0x92868632869082969286867386326032
private theorem box12112_22_gram318_checked : box12112_22_gram318.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram317_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram318_run (by decide +kernel)

private def box12112_22_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram317_right.bind (run row12112Orientation.signs 13 0x6198819681638690908690718690918386739362906261326032))).map Grid.toRows)
private def box12112_22_gram319_run0 : Option (Grid 12) := box12112_22_gram319_run0Rows.map Grid.ofRows
private theorem box12112_22_gram319_run0_eq : (box12112_22_gram317_right.bind (run row12112Orientation.signs 13 0x6198819681638690908690718690918386739362906261326032)) = box12112_22_gram319_run0 := by decide +kernel

private theorem box12112_22_gram319_run : box12112_22_gram317_right.bind (run row12112Orientation.signs 13 0x6198819681638690908690718690918386739362906261326032) = box12112_22_gram319_run0 :=
  box12112_22_gram319_run0_eq

def box12112_22_gram319 : Tree 12 := .close 13 0x6198819681638690908690718690918386739362906261326032
private theorem box12112_22_gram319_checked : box12112_22_gram319.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram317_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram319_run (by decide +kernel)

def box12112_22_gram317 : Tree 12 := .split 18 0x907170329271728575217283918371839362906281528052863281325132503292712130 3 6 (6571999275863) box12112_22_gram318 box12112_22_gram319
private theorem box12112_22_gram317_checked : box12112_22_gram317.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram316_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram317_run box12112_22_gram317_left_eq box12112_22_gram317_right_eq box12112_22_gram318_checked box12112_22_gram319_checked

private def box12112_22_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram316_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_22_gram320_run0 : Option (Grid 12) := box12112_22_gram320_run0Rows.map Grid.ofRows
private theorem box12112_22_gram320_run0_eq : (box12112_22_gram316_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_22_gram320_run0 := by decide +kernel

private theorem box12112_22_gram320_run : box12112_22_gram316_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_22_gram320_run0 :=
  box12112_22_gram320_run0_eq

def box12112_22_gram320 : Tree 12 := .close 1 0x8032
private theorem box12112_22_gram320_checked : box12112_22_gram320.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram316_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram320_run (by decide +kernel)

def box12112_22_gram316 : Tree 12 := .split 1 0x7283 2 3 (64717047700981) box12112_22_gram317 box12112_22_gram320
private theorem box12112_22_gram316_checked : box12112_22_gram316.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram315_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram316_run box12112_22_gram316_left_eq box12112_22_gram316_right_eq box12112_22_gram317_checked box12112_22_gram320_checked

private theorem box12112_22_gram321_run : box12112_22_gram315_right.bind (run row12112Orientation.signs 0 0x0) = box12112_22_gram315_right :=
  run_from_zero row12112Orientation.signs 0 box12112_22_gram315_right

private def box12112_22_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram315_right 0 0 2 3 (64717047700981) false).map Grid.toRows)
private def box12112_22_gram321_left : Option (Grid 12) := box12112_22_gram321_leftRows.map Grid.ofRows
private theorem box12112_22_gram321_left_eq : splitChild? row12112Orientation.signs box12112_22_gram315_right 0 0 2 3 (64717047700981) false = box12112_22_gram321_left := by decide +kernel

private def box12112_22_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram315_right 0 0 2 3 (64717047700981) true).map Grid.toRows)
private def box12112_22_gram321_right : Option (Grid 12) := box12112_22_gram321_rightRows.map Grid.ofRows
private theorem box12112_22_gram321_right_eq : splitChild? row12112Orientation.signs box12112_22_gram315_right 0 0 2 3 (64717047700981) true = box12112_22_gram321_right := by decide +kernel

private def box12112_22_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram321_left.bind (run row12112Orientation.signs 9 0x7285927175217285b1627521728351322130))).map Grid.toRows)
private def box12112_22_gram322_run0 : Option (Grid 12) := box12112_22_gram322_run0Rows.map Grid.ofRows
private theorem box12112_22_gram322_run0_eq : (box12112_22_gram321_left.bind (run row12112Orientation.signs 9 0x7285927175217285b1627521728351322130)) = box12112_22_gram322_run0 := by decide +kernel

private theorem box12112_22_gram322_run : box12112_22_gram321_left.bind (run row12112Orientation.signs 9 0x7285927175217285b1627521728351322130) = box12112_22_gram322_run0 :=
  box12112_22_gram322_run0_eq

private def box12112_22_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram322_run0 0 0 3 6 (6571999275863) false).map Grid.toRows)
private def box12112_22_gram322_left : Option (Grid 12) := box12112_22_gram322_leftRows.map Grid.ofRows
private theorem box12112_22_gram322_left_eq : splitChild? row12112Orientation.signs box12112_22_gram322_run0 0 0 3 6 (6571999275863) false = box12112_22_gram322_left := by decide +kernel

private def box12112_22_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram322_run0 0 0 3 6 (6571999275863) true).map Grid.toRows)
private def box12112_22_gram322_right : Option (Grid 12) := box12112_22_gram322_rightRows.map Grid.ofRows
private theorem box12112_22_gram322_right_eq : splitChild? row12112Orientation.signs box12112_22_gram322_run0 0 0 3 6 (6571999275863) true = box12112_22_gram322_right := by decide +kernel

private def box12112_22_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram322_left.bind (run row12112Orientation.signs 3 0xb26393629062))).map Grid.toRows)
private def box12112_22_gram323_run0 : Option (Grid 12) := box12112_22_gram323_run0Rows.map Grid.ofRows
private theorem box12112_22_gram323_run0_eq : (box12112_22_gram322_left.bind (run row12112Orientation.signs 3 0xb26393629062)) = box12112_22_gram323_run0 := by decide +kernel

private theorem box12112_22_gram323_run : box12112_22_gram322_left.bind (run row12112Orientation.signs 3 0xb26393629062) = box12112_22_gram323_run0 :=
  box12112_22_gram323_run0_eq

private def box12112_22_gram323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram323_run0 0 0 2 8 (-128174959840616) false).map Grid.toRows)
private def box12112_22_gram323_left : Option (Grid 12) := box12112_22_gram323_leftRows.map Grid.ofRows
private theorem box12112_22_gram323_left_eq : splitChild? row12112Orientation.signs box12112_22_gram323_run0 0 0 2 8 (-128174959840616) false = box12112_22_gram323_left := by decide +kernel

private def box12112_22_gram323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram323_run0 0 0 2 8 (-128174959840616) true).map Grid.toRows)
private def box12112_22_gram323_right : Option (Grid 12) := box12112_22_gram323_rightRows.map Grid.ofRows
private theorem box12112_22_gram323_right_eq : splitChild? row12112Orientation.signs box12112_22_gram323_run0 0 0 2 8 (-128174959840616) true = box12112_22_gram323_right := by decide +kernel

private def box12112_22_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram323_left.bind (run row12112Orientation.signs 13 0x7132728575217132728575217285703275217285728391838132))).map Grid.toRows)
private def box12112_22_gram324_run0 : Option (Grid 12) := box12112_22_gram324_run0Rows.map Grid.ofRows
private theorem box12112_22_gram324_run0_eq : (box12112_22_gram323_left.bind (run row12112Orientation.signs 13 0x7132728575217132728575217285703275217285728391838132)) = box12112_22_gram324_run0 := by decide +kernel

private theorem box12112_22_gram324_run : box12112_22_gram323_left.bind (run row12112Orientation.signs 13 0x7132728575217132728575217285703275217285728391838132) = box12112_22_gram324_run0 :=
  box12112_22_gram324_run0_eq

private def box12112_22_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram324_run0 0 0 2 3 (58180201485000) false).map Grid.toRows)
private def box12112_22_gram324_left : Option (Grid 12) := box12112_22_gram324_leftRows.map Grid.ofRows
private theorem box12112_22_gram324_left_eq : splitChild? row12112Orientation.signs box12112_22_gram324_run0 0 0 2 3 (58180201485000) false = box12112_22_gram324_left := by decide +kernel

private def box12112_22_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram324_run0 0 0 2 3 (58180201485000) true).map Grid.toRows)
private def box12112_22_gram324_right : Option (Grid 12) := box12112_22_gram324_rightRows.map Grid.ofRows
private theorem box12112_22_gram324_right_eq : splitChild? row12112Orientation.signs box12112_22_gram324_run0 0 0 2 3 (58180201485000) true = box12112_22_gram324_right := by decide +kernel

private def box12112_22_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram324_left.bind (run row12112Orientation.signs 15 0x21b7b1a5b563b263b372b263b372653271325132a1947283b26353822130))).map Grid.toRows)
private def box12112_22_gram325_run0 : Option (Grid 12) := box12112_22_gram325_run0Rows.map Grid.ofRows
private theorem box12112_22_gram325_run0_eq : (box12112_22_gram324_left.bind (run row12112Orientation.signs 15 0x21b7b1a5b563b263b372b263b372653271325132a1947283b26353822130)) = box12112_22_gram325_run0 := by decide +kernel

private theorem box12112_22_gram325_run : box12112_22_gram324_left.bind (run row12112Orientation.signs 15 0x21b7b1a5b563b263b372b263b372653271325132a1947283b26353822130) = box12112_22_gram325_run0 :=
  box12112_22_gram325_run0_eq

def box12112_22_gram325 : Tree 12 := .close 15 0x21b7b1a5b563b263b372b263b372653271325132a1947283b26353822130
private theorem box12112_22_gram325_checked : box12112_22_gram325.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram324_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram325_run (by decide +kernel)

private def box12112_22_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram324_right.bind (run row12112Orientation.signs 19 0x6198819681939183936292718690928690628652805286326532813261326032503290712130))).map Grid.toRows)
private def box12112_22_gram326_run0 : Option (Grid 12) := box12112_22_gram326_run0Rows.map Grid.ofRows
private theorem box12112_22_gram326_run0_eq : (box12112_22_gram324_right.bind (run row12112Orientation.signs 19 0x6198819681939183936292718690928690628652805286326532813261326032503290712130)) = box12112_22_gram326_run0 := by decide +kernel

private theorem box12112_22_gram326_run : box12112_22_gram324_right.bind (run row12112Orientation.signs 19 0x6198819681939183936292718690928690628652805286326532813261326032503290712130) = box12112_22_gram326_run0 :=
  box12112_22_gram326_run0_eq

def box12112_22_gram326 : Tree 12 := .close 19 0x6198819681939183936292718690928690628652805286326532813261326032503290712130
private theorem box12112_22_gram326_checked : box12112_22_gram326.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram324_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram326_run (by decide +kernel)

def box12112_22_gram324 : Tree 12 := .split 13 0x7132728575217132728575217285703275217285728391838132 2 3 (58180201485000) box12112_22_gram325 box12112_22_gram326
private theorem box12112_22_gram324_checked : box12112_22_gram324.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram323_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram324_run box12112_22_gram324_left_eq box12112_22_gram324_right_eq box12112_22_gram325_checked box12112_22_gram326_checked

private def box12112_22_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram323_right.bind (run row12112Orientation.signs 30 0x5283532151baa152b132a2b1b1a5b563b372a152b132a285b263b372a8b5b873b563b263b372b263b372b263b37265325132a1947283918353828132))).map Grid.toRows)
private def box12112_22_gram327_run0 : Option (Grid 12) := box12112_22_gram327_run0Rows.map Grid.ofRows
private theorem box12112_22_gram327_run0_eq : (box12112_22_gram323_right.bind (run row12112Orientation.signs 30 0x5283532151baa152b132a2b1b1a5b563b372a152b132a285b263b372a8b5b873b563b263b372b263b372b263b37265325132a1947283918353828132)) = box12112_22_gram327_run0 := by decide +kernel

private theorem box12112_22_gram327_run : box12112_22_gram323_right.bind (run row12112Orientation.signs 30 0x5283532151baa152b132a2b1b1a5b563b372a152b132a285b263b372a8b5b873b563b263b372b263b372b263b37265325132a1947283918353828132) = box12112_22_gram327_run0 :=
  box12112_22_gram327_run0_eq

def box12112_22_gram327 : Tree 12 := .close 30 0x5283532151baa152b132a2b1b1a5b563b372a152b132a285b263b372a8b5b873b563b263b372b263b372b263b37265325132a1947283918353828132
private theorem box12112_22_gram327_checked : box12112_22_gram327.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram323_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram327_run (by decide +kernel)

def box12112_22_gram323 : Tree 12 := .split 3 0xb26393629062 2 8 (-128174959840616) box12112_22_gram324 box12112_22_gram327
private theorem box12112_22_gram323_checked : box12112_22_gram323.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram322_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram323_run box12112_22_gram323_left_eq box12112_22_gram323_right_eq box12112_22_gram324_checked box12112_22_gram327_checked

private def box12112_22_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram322_right.bind (run row12112Orientation.signs 3 0xb26365326032))).map Grid.toRows)
private def box12112_22_gram328_run0 : Option (Grid 12) := box12112_22_gram328_run0Rows.map Grid.ofRows
private theorem box12112_22_gram328_run0_eq : (box12112_22_gram322_right.bind (run row12112Orientation.signs 3 0xb26365326032)) = box12112_22_gram328_run0 := by decide +kernel

private theorem box12112_22_gram328_run : box12112_22_gram322_right.bind (run row12112Orientation.signs 3 0xb26365326032) = box12112_22_gram328_run0 :=
  box12112_22_gram328_run0_eq

private def box12112_22_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram328_run0 0 0 2 8 (-128174959840616) false).map Grid.toRows)
private def box12112_22_gram328_left : Option (Grid 12) := box12112_22_gram328_leftRows.map Grid.ofRows
private theorem box12112_22_gram328_left_eq : splitChild? row12112Orientation.signs box12112_22_gram328_run0 0 0 2 8 (-128174959840616) false = box12112_22_gram328_left := by decide +kernel

private def box12112_22_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram328_run0 0 0 2 8 (-128174959840616) true).map Grid.toRows)
private def box12112_22_gram328_right : Option (Grid 12) := box12112_22_gram328_rightRows.map Grid.ofRows
private theorem box12112_22_gram328_right_eq : splitChild? row12112Orientation.signs box12112_22_gram328_run0 0 0 2 8 (-128174959840616) true = box12112_22_gram328_right := by decide +kernel

private def box12112_22_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram328_left.bind (run row12112Orientation.signs 32 0x9183b263b37271327285b263b37293627521b263b372b263b37271327285b263b372b263b37275217285b263b372713275217285b263b37271327521b263b3727285752172857283718381528132))).map Grid.toRows)
private def box12112_22_gram329_run0 : Option (Grid 12) := box12112_22_gram329_run0Rows.map Grid.ofRows
private theorem box12112_22_gram329_run0_eq : (box12112_22_gram328_left.bind (run row12112Orientation.signs 32 0x9183b263b37271327285b263b37293627521b263b372b263b37271327285b263b372b263b37275217285b263b372713275217285b263b37271327521b263b3727285752172857283718381528132)) = box12112_22_gram329_run0 := by decide +kernel

private def box12112_22_gram329_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram329_run0.bind (run row12112Orientation.signs 7 0x9183b263b37271327285b263b372))).map Grid.toRows)
private def box12112_22_gram329_run32 : Option (Grid 12) := box12112_22_gram329_run32Rows.map Grid.ofRows
private theorem box12112_22_gram329_run32_eq : (box12112_22_gram329_run0.bind (run row12112Orientation.signs 7 0x9183b263b37271327285b263b372)) = box12112_22_gram329_run32 := by decide +kernel

private theorem box12112_22_gram329_run : box12112_22_gram328_left.bind (run row12112Orientation.signs 39 0x9183b263b37271327285b263b37293627521b263b372b263b37271327285b263b372b263b37275217285b263b372713275217285b263b37271327521b263b3727285752172857283718381528132) = box12112_22_gram329_run32 :=
  run_from_eq row12112Orientation.signs 32 7 0x9183b263b37271327285b263b37293627521b263b372b263b37271327285b263b372b263b37275217285b263b372713275217285b263b37271327521b263b3727285752172857283718381528132 box12112_22_gram329_run0_eq (box12112_22_gram329_run32_eq)

private def box12112_22_gram329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram329_run32 0 0 2 3 (58180201485000) false).map Grid.toRows)
private def box12112_22_gram329_left : Option (Grid 12) := box12112_22_gram329_leftRows.map Grid.ofRows
private theorem box12112_22_gram329_left_eq : splitChild? row12112Orientation.signs box12112_22_gram329_run32 0 0 2 3 (58180201485000) false = box12112_22_gram329_left := by decide +kernel

private def box12112_22_gram329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram329_run32 0 0 2 3 (58180201485000) true).map Grid.toRows)
private def box12112_22_gram329_right : Option (Grid 12) := box12112_22_gram329_rightRows.map Grid.ofRows
private theorem box12112_22_gram329_right_eq : splitChild? row12112Orientation.signs box12112_22_gram329_run32 0 0 2 3 (58180201485000) true = box12112_22_gram329_right := by decide +kernel

private def box12112_22_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram329_left.bind (run row12112Orientation.signs 17 0xb73272b1b321b1a5a19472839183b563b2635382b37293626532b132713251322130))).map Grid.toRows)
private def box12112_22_gram330_run0 : Option (Grid 12) := box12112_22_gram330_run0Rows.map Grid.ofRows
private theorem box12112_22_gram330_run0_eq : (box12112_22_gram329_left.bind (run row12112Orientation.signs 17 0xb73272b1b321b1a5a19472839183b563b2635382b37293626532b132713251322130)) = box12112_22_gram330_run0 := by decide +kernel

private theorem box12112_22_gram330_run : box12112_22_gram329_left.bind (run row12112Orientation.signs 17 0xb73272b1b321b1a5a19472839183b563b2635382b37293626532b132713251322130) = box12112_22_gram330_run0 :=
  box12112_22_gram330_run0_eq

def box12112_22_gram330 : Tree 12 := .close 17 0xb73272b1b321b1a5a19472839183b563b2635382b37293626532b132713251322130
private theorem box12112_22_gram330_checked : box12112_22_gram330.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram329_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram330_run (by decide +kernel)

private def box12112_22_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram329_right.bind (run row12112Orientation.signs 32 0x543254b142b1b491b961546142515321b480b96054ba51bab1a5a1949183b873b563b063a982b372b172b9629362a152b4327132a2b18491439192719071a2519031b32142109286b1a57285a194728391837183b563b26370634253b3729362865281528052863276326532b13281326132513260325032927175212130))).map Grid.toRows)
private def box12112_22_gram331_run0 : Option (Grid 12) := box12112_22_gram331_run0Rows.map Grid.ofRows
private theorem box12112_22_gram331_run0_eq : (box12112_22_gram329_right.bind (run row12112Orientation.signs 32 0x543254b142b1b491b961546142515321b480b96054ba51bab1a5a1949183b873b563b063a982b372b172b9629362a152b4327132a2b18491439192719071a2519031b32142109286b1a57285a194728391837183b563b26370634253b3729362865281528052863276326532b13281326132513260325032927175212130)) = box12112_22_gram331_run0 := by decide +kernel

private def box12112_22_gram331_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram331_run0.bind (run row12112Orientation.signs 31 0x543254b142b1b491b961546142515321b480b96054ba51bab1a5a1949183b873b563b063a982b372b172b9629362a152b4327132a2b18491439192719071))).map Grid.toRows)
private def box12112_22_gram331_run32 : Option (Grid 12) := box12112_22_gram331_run32Rows.map Grid.ofRows
private theorem box12112_22_gram331_run32_eq : (box12112_22_gram331_run0.bind (run row12112Orientation.signs 31 0x543254b142b1b491b961546142515321b480b96054ba51bab1a5a1949183b873b563b063a982b372b172b9629362a152b4327132a2b18491439192719071)) = box12112_22_gram331_run32 := by decide +kernel

private theorem box12112_22_gram331_run : box12112_22_gram329_right.bind (run row12112Orientation.signs 63 0x543254b142b1b491b961546142515321b480b96054ba51bab1a5a1949183b873b563b063a982b372b172b9629362a152b4327132a2b18491439192719071a2519031b32142109286b1a57285a194728391837183b563b26370634253b3729362865281528052863276326532b13281326132513260325032927175212130) = box12112_22_gram331_run32 :=
  run_from_eq row12112Orientation.signs 32 31 0x543254b142b1b491b961546142515321b480b96054ba51bab1a5a1949183b873b563b063a982b372b172b9629362a152b4327132a2b18491439192719071a2519031b32142109286b1a57285a194728391837183b563b26370634253b3729362865281528052863276326532b13281326132513260325032927175212130 box12112_22_gram331_run0_eq (box12112_22_gram331_run32_eq)

def box12112_22_gram331 : Tree 12 := .close 63 0x543254b142b1b491b961546142515321b480b96054ba51bab1a5a1949183b873b563b063a982b372b172b9629362a152b4327132a2b18491439192719071a2519031b32142109286b1a57285a194728391837183b563b26370634253b3729362865281528052863276326532b13281326132513260325032927175212130
private theorem box12112_22_gram331_checked : box12112_22_gram331.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram329_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram331_run (by decide +kernel)

def box12112_22_gram329 : Tree 12 := .split 39 0x9183b263b37271327285b263b37293627521b263b372b263b37271327285b263b372b263b37275217285b263b372713275217285b263b37271327521b263b3727285752172857283718381528132 2 3 (58180201485000) box12112_22_gram330 box12112_22_gram331
private theorem box12112_22_gram329_checked : box12112_22_gram329.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram328_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram329_run box12112_22_gram329_left_eq box12112_22_gram329_right_eq box12112_22_gram330_checked box12112_22_gram331_checked

private def box12112_22_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram328_right.bind (run row12112Orientation.signs 32 0x81535382518281328251532151bab1a5a1949183b563b3729362a152b132a2b19271a150a0b8a8b5b1a5a285a1949183b873b863b563b263b063b372b172936292719183b263b372936281329271b2638063b3728152a052863265327132513250327283538250828652))).map Grid.toRows)
private def box12112_22_gram332_run0 : Option (Grid 12) := box12112_22_gram332_run0Rows.map Grid.ofRows
private theorem box12112_22_gram332_run0_eq : (box12112_22_gram328_right.bind (run row12112Orientation.signs 32 0x81535382518281328251532151bab1a5a1949183b563b3729362a152b132a2b19271a150a0b8a8b5b1a5a285a1949183b873b863b563b263b063b372b172936292719183b263b372936281329271b2638063b3728152a052863265327132513250327283538250828652)) = box12112_22_gram332_run0 := by decide +kernel

private def box12112_22_gram332_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram332_run0.bind (run row12112Orientation.signs 21 0x81535382518281328251532151bab1a5a1949183b563b3729362a152b132a2b19271a150a0b8a8b5b1a5))).map Grid.toRows)
private def box12112_22_gram332_run32 : Option (Grid 12) := box12112_22_gram332_run32Rows.map Grid.ofRows
private theorem box12112_22_gram332_run32_eq : (box12112_22_gram332_run0.bind (run row12112Orientation.signs 21 0x81535382518281328251532151bab1a5a1949183b563b3729362a152b132a2b19271a150a0b8a8b5b1a5)) = box12112_22_gram332_run32 := by decide +kernel

private theorem box12112_22_gram332_run : box12112_22_gram328_right.bind (run row12112Orientation.signs 53 0x81535382518281328251532151bab1a5a1949183b563b3729362a152b132a2b19271a150a0b8a8b5b1a5a285a1949183b873b863b563b263b063b372b172936292719183b263b372936281329271b2638063b3728152a052863265327132513250327283538250828652) = box12112_22_gram332_run32 :=
  run_from_eq row12112Orientation.signs 32 21 0x81535382518281328251532151bab1a5a1949183b563b3729362a152b132a2b19271a150a0b8a8b5b1a5a285a1949183b873b863b563b263b063b372b172936292719183b263b372936281329271b2638063b3728152a052863265327132513250327283538250828652 box12112_22_gram332_run0_eq (box12112_22_gram332_run32_eq)

def box12112_22_gram332 : Tree 12 := .close 53 0x81535382518281328251532151bab1a5a1949183b563b3729362a152b132a2b19271a150a0b8a8b5b1a5a285a1949183b873b863b563b263b063b372b172936292719183b263b372936281329271b2638063b3728152a052863265327132513250327283538250828652
private theorem box12112_22_gram332_checked : box12112_22_gram332.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram328_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram332_run (by decide +kernel)

def box12112_22_gram328 : Tree 12 := .split 3 0xb26365326032 2 8 (-128174959840616) box12112_22_gram329 box12112_22_gram332
private theorem box12112_22_gram328_checked : box12112_22_gram328.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram322_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram328_run box12112_22_gram328_left_eq box12112_22_gram328_right_eq box12112_22_gram329_checked box12112_22_gram332_checked

def box12112_22_gram322 : Tree 12 := .split 9 0x7285927175217285b1627521728351322130 3 6 (6571999275863) box12112_22_gram323 box12112_22_gram328
private theorem box12112_22_gram322_checked : box12112_22_gram322.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram321_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram322_run box12112_22_gram322_left_eq box12112_22_gram322_right_eq box12112_22_gram323_checked box12112_22_gram328_checked

private def box12112_22_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram321_right.bind (run row12112Orientation.signs 8 0x72859271752172838632813251322130))).map Grid.toRows)
private def box12112_22_gram333_run0 : Option (Grid 12) := box12112_22_gram333_run0Rows.map Grid.ofRows
private theorem box12112_22_gram333_run0_eq : (box12112_22_gram321_right.bind (run row12112Orientation.signs 8 0x72859271752172838632813251322130)) = box12112_22_gram333_run0 := by decide +kernel

private theorem box12112_22_gram333_run : box12112_22_gram321_right.bind (run row12112Orientation.signs 8 0x72859271752172838632813251322130) = box12112_22_gram333_run0 :=
  box12112_22_gram333_run0_eq

private def box12112_22_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram333_run0 0 0 3 6 (6571999275863) false).map Grid.toRows)
private def box12112_22_gram333_left : Option (Grid 12) := box12112_22_gram333_leftRows.map Grid.ofRows
private theorem box12112_22_gram333_left_eq : splitChild? row12112Orientation.signs box12112_22_gram333_run0 0 0 3 6 (6571999275863) false = box12112_22_gram333_left := by decide +kernel

private def box12112_22_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram333_run0 0 0 3 6 (6571999275863) true).map Grid.toRows)
private def box12112_22_gram333_right : Option (Grid 12) := box12112_22_gram333_rightRows.map Grid.ofRows
private theorem box12112_22_gram333_right_eq : splitChild? row12112Orientation.signs box12112_22_gram333_run0 0 0 3 6 (6571999275863) true = box12112_22_gram333_right := by decide +kernel

private def box12112_22_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram333_left.bind (run row12112Orientation.signs 12 0x907170639271768391838673936290628632653261326032))).map Grid.toRows)
private def box12112_22_gram334_run0 : Option (Grid 12) := box12112_22_gram334_run0Rows.map Grid.ofRows
private theorem box12112_22_gram334_run0_eq : (box12112_22_gram333_left.bind (run row12112Orientation.signs 12 0x907170639271768391838673936290628632653261326032)) = box12112_22_gram334_run0 := by decide +kernel

private theorem box12112_22_gram334_run : box12112_22_gram333_left.bind (run row12112Orientation.signs 12 0x907170639271768391838673936290628632653261326032) = box12112_22_gram334_run0 :=
  box12112_22_gram334_run0_eq

private def box12112_22_gram334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram334_run0 0 0 2 8 (-128174959840616) false).map Grid.toRows)
private def box12112_22_gram334_left : Option (Grid 12) := box12112_22_gram334_leftRows.map Grid.ofRows
private theorem box12112_22_gram334_left_eq : splitChild? row12112Orientation.signs box12112_22_gram334_run0 0 0 2 8 (-128174959840616) false = box12112_22_gram334_left := by decide +kernel

private def box12112_22_gram334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram334_run0 0 0 2 8 (-128174959840616) true).map Grid.toRows)
private def box12112_22_gram334_right : Option (Grid 12) := box12112_22_gram334_rightRows.map Grid.ofRows
private theorem box12112_22_gram334_right_eq : splitChild? row12112Orientation.signs box12112_22_gram334_run0 0 0 2 8 (-128174959840616) true = box12112_22_gram334_right := by decide +kernel

private def box12112_22_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram334_left.bind (run row12112Orientation.signs 3 0x829692868632))).map Grid.toRows)
private def box12112_22_gram335_run0 : Option (Grid 12) := box12112_22_gram335_run0Rows.map Grid.ofRows
private theorem box12112_22_gram335_run0_eq : (box12112_22_gram334_left.bind (run row12112Orientation.signs 3 0x829692868632)) = box12112_22_gram335_run0 := by decide +kernel

private theorem box12112_22_gram335_run : box12112_22_gram334_left.bind (run row12112Orientation.signs 3 0x829692868632) = box12112_22_gram335_run0 :=
  box12112_22_gram335_run0_eq

def box12112_22_gram335 : Tree 12 := .close 3 0x829692868632
private theorem box12112_22_gram335_checked : box12112_22_gram335.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram334_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram335_run (by decide +kernel)

private def box12112_22_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram334_right.bind (run row12112Orientation.signs 30 0x916464916481648061989183816380639382936284919271869092869183936290629271907186909286718381638063907186907183865281528132))).map Grid.toRows)
private def box12112_22_gram336_run0 : Option (Grid 12) := box12112_22_gram336_run0Rows.map Grid.ofRows
private theorem box12112_22_gram336_run0_eq : (box12112_22_gram334_right.bind (run row12112Orientation.signs 30 0x916464916481648061989183816380639382936284919271869092869183936290629271907186909286718381638063907186907183865281528132)) = box12112_22_gram336_run0 := by decide +kernel

private theorem box12112_22_gram336_run : box12112_22_gram334_right.bind (run row12112Orientation.signs 30 0x916464916481648061989183816380639382936284919271869092869183936290629271907186909286718381638063907186907183865281528132) = box12112_22_gram336_run0 :=
  box12112_22_gram336_run0_eq

def box12112_22_gram336 : Tree 12 := .close 30 0x916464916481648061989183816380639382936284919271869092869183936290629271907186909286718381638063907186907183865281528132
private theorem box12112_22_gram336_checked : box12112_22_gram336.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram334_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram336_run (by decide +kernel)

def box12112_22_gram334 : Tree 12 := .split 12 0x907170639271768391838673936290628632653261326032 2 8 (-128174959840616) box12112_22_gram335 box12112_22_gram336
private theorem box12112_22_gram334_checked : box12112_22_gram334.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram333_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram334_run box12112_22_gram334_left_eq box12112_22_gram334_right_eq box12112_22_gram335_checked box12112_22_gram336_checked

private def box12112_22_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram333_right.bind (run row12112Orientation.signs 4 0x8673906261326032))).map Grid.toRows)
private def box12112_22_gram337_run0 : Option (Grid 12) := box12112_22_gram337_run0Rows.map Grid.ofRows
private theorem box12112_22_gram337_run0_eq : (box12112_22_gram333_right.bind (run row12112Orientation.signs 4 0x8673906261326032)) = box12112_22_gram337_run0 := by decide +kernel

private theorem box12112_22_gram337_run : box12112_22_gram333_right.bind (run row12112Orientation.signs 4 0x8673906261326032) = box12112_22_gram337_run0 :=
  box12112_22_gram337_run0_eq

private def box12112_22_gram337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram337_run0 0 0 2 8 (-128174959840616) false).map Grid.toRows)
private def box12112_22_gram337_left : Option (Grid 12) := box12112_22_gram337_leftRows.map Grid.ofRows
private theorem box12112_22_gram337_left_eq : splitChild? row12112Orientation.signs box12112_22_gram337_run0 0 0 2 8 (-128174959840616) false = box12112_22_gram337_left := by decide +kernel

private def box12112_22_gram337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram337_run0 0 0 2 8 (-128174959840616) true).map Grid.toRows)
private def box12112_22_gram337_right : Option (Grid 12) := box12112_22_gram337_rightRows.map Grid.ofRows
private theorem box12112_22_gram337_right_eq : splitChild? row12112Orientation.signs box12112_22_gram337_run0 0 0 2 8 (-128174959840616) true = box12112_22_gram337_right := by decide +kernel

private def box12112_22_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram337_left.bind (run row12112Orientation.signs 12 0x819681939183869293629271928672839183936286328132))).map Grid.toRows)
private def box12112_22_gram338_run0 : Option (Grid 12) := box12112_22_gram338_run0Rows.map Grid.ofRows
private theorem box12112_22_gram338_run0_eq : (box12112_22_gram337_left.bind (run row12112Orientation.signs 12 0x819681939183869293629271928672839183936286328132)) = box12112_22_gram338_run0 := by decide +kernel

private theorem box12112_22_gram338_run : box12112_22_gram337_left.bind (run row12112Orientation.signs 12 0x819681939183869293629271928672839183936286328132) = box12112_22_gram338_run0 :=
  box12112_22_gram338_run0_eq

def box12112_22_gram338 : Tree 12 := .close 12 0x819681939183869293629271928672839183936286328132
private theorem box12112_22_gram338_checked : box12112_22_gram338.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram337_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram338_run (by decide +kernel)

private def box12112_22_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram337_right.bind (run row12112Orientation.signs 10 0x8690907191837063768371839362815281329271))).map Grid.toRows)
private def box12112_22_gram339_run0 : Option (Grid 12) := box12112_22_gram339_run0Rows.map Grid.ofRows
private theorem box12112_22_gram339_run0_eq : (box12112_22_gram337_right.bind (run row12112Orientation.signs 10 0x8690907191837063768371839362815281329271)) = box12112_22_gram339_run0 := by decide +kernel

private theorem box12112_22_gram339_run : box12112_22_gram337_right.bind (run row12112Orientation.signs 10 0x8690907191837063768371839362815281329271) = box12112_22_gram339_run0 :=
  box12112_22_gram339_run0_eq

private def box12112_22_gram339_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram339_run0 0 0 2 3 (71253893916962) false).map Grid.toRows)
private def box12112_22_gram339_left : Option (Grid 12) := box12112_22_gram339_leftRows.map Grid.ofRows
private theorem box12112_22_gram339_left_eq : splitChild? row12112Orientation.signs box12112_22_gram339_run0 0 0 2 3 (71253893916962) false = box12112_22_gram339_left := by decide +kernel

private def box12112_22_gram339_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram339_run0 0 0 2 3 (71253893916962) true).map Grid.toRows)
private def box12112_22_gram339_right : Option (Grid 12) := box12112_22_gram339_rightRows.map Grid.ofRows
private theorem box12112_22_gram339_right_eq : splitChild? row12112Orientation.signs box12112_22_gram339_run0 0 0 2 3 (71253893916962) true = box12112_22_gram339_right := by decide +kernel

private def box12112_22_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram339_left.bind (run row12112Orientation.signs 20 0x91646491648164808196918393628132849192869183816380639362863281326132603292712130))).map Grid.toRows)
private def box12112_22_gram340_run0 : Option (Grid 12) := box12112_22_gram340_run0Rows.map Grid.ofRows
private theorem box12112_22_gram340_run0_eq : (box12112_22_gram339_left.bind (run row12112Orientation.signs 20 0x91646491648164808196918393628132849192869183816380639362863281326132603292712130)) = box12112_22_gram340_run0 := by decide +kernel

private theorem box12112_22_gram340_run : box12112_22_gram339_left.bind (run row12112Orientation.signs 20 0x91646491648164808196918393628132849192869183816380639362863281326132603292712130) = box12112_22_gram340_run0 :=
  box12112_22_gram340_run0_eq

def box12112_22_gram340 : Tree 12 := .close 20 0x91646491648164808196918393628132849192869183816380639362863281326132603292712130
private theorem box12112_22_gram340_checked : box12112_22_gram340.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram339_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram340_run (by decide +kernel)

private def box12112_22_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram339_right.bind (run row12112Orientation.signs 11 0x81969183869293629271928672838632813261322130))).map Grid.toRows)
private def box12112_22_gram341_run0 : Option (Grid 12) := box12112_22_gram341_run0Rows.map Grid.ofRows
private theorem box12112_22_gram341_run0_eq : (box12112_22_gram339_right.bind (run row12112Orientation.signs 11 0x81969183869293629271928672838632813261322130)) = box12112_22_gram341_run0 := by decide +kernel

private theorem box12112_22_gram341_run : box12112_22_gram339_right.bind (run row12112Orientation.signs 11 0x81969183869293629271928672838632813261322130) = box12112_22_gram341_run0 :=
  box12112_22_gram341_run0_eq

def box12112_22_gram341 : Tree 12 := .close 11 0x81969183869293629271928672838632813261322130
private theorem box12112_22_gram341_checked : box12112_22_gram341.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram339_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram341_run (by decide +kernel)

def box12112_22_gram339 : Tree 12 := .split 10 0x8690907191837063768371839362815281329271 2 3 (71253893916962) box12112_22_gram340 box12112_22_gram341
private theorem box12112_22_gram339_checked : box12112_22_gram339.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram337_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram339_run box12112_22_gram339_left_eq box12112_22_gram339_right_eq box12112_22_gram340_checked box12112_22_gram341_checked

def box12112_22_gram337 : Tree 12 := .split 4 0x8673906261326032 2 8 (-128174959840616) box12112_22_gram338 box12112_22_gram339
private theorem box12112_22_gram337_checked : box12112_22_gram337.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram333_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram337_run box12112_22_gram337_left_eq box12112_22_gram337_right_eq box12112_22_gram338_checked box12112_22_gram339_checked

def box12112_22_gram333 : Tree 12 := .split 8 0x72859271752172838632813251322130 3 6 (6571999275863) box12112_22_gram334 box12112_22_gram337
private theorem box12112_22_gram333_checked : box12112_22_gram333.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram321_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram333_run box12112_22_gram333_left_eq box12112_22_gram333_right_eq box12112_22_gram334_checked box12112_22_gram337_checked

def box12112_22_gram321 : Tree 12 := .split 0 0x0 2 3 (64717047700981) box12112_22_gram322 box12112_22_gram333
private theorem box12112_22_gram321_checked : box12112_22_gram321.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram315_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram321_run box12112_22_gram321_left_eq box12112_22_gram321_right_eq box12112_22_gram322_checked box12112_22_gram333_checked

def box12112_22_gram315 : Tree 12 := .split 5 0x50635162653261326032 2 8 (-139583736444562) box12112_22_gram316 box12112_22_gram321
private theorem box12112_22_gram315_checked : box12112_22_gram315.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram295_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram315_run box12112_22_gram315_left_eq box12112_22_gram315_right_eq box12112_22_gram316_checked box12112_22_gram321_checked

def box12112_22_gram295 : Tree 12 := .split 2 0x72832130 3 6 (-5278847594277) box12112_22_gram296 box12112_22_gram315
theorem box12112_22_gram295_checked : box12112_22_gram295.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram217_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram295_run box12112_22_gram295_left_eq box12112_22_gram295_right_eq box12112_22_gram296_checked box12112_22_gram315_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
