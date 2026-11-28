module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27938Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27938Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27938 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27938_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27938Pattern row27938Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box27938_11_start : Option (Grid 12) := box27938_11_startRows.map Grid.ofRows
private theorem box27938_11_start_eq : (some (angleStart row27938Pattern row27938Cuts (208590549928640, 208959985835573))) = box27938_11_start := by decide +kernel

private def box27938_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_11_start.bind (run row27938Orientation.signs 8 0x32107184a26491537642704221303210))).map Grid.toRows)
private def box27938_11_gram0_run0 : Option (Grid 12) := box27938_11_gram0_run0Rows.map Grid.ofRows
private theorem box27938_11_gram0_run0_eq : (box27938_11_start.bind (run row27938Orientation.signs 8 0x32107184a26491537642704221303210)) = box27938_11_gram0_run0 := by decide +kernel

private theorem box27938_11_gram0_run : box27938_11_start.bind (run row27938Orientation.signs 8 0x32107184a26491537642704221303210) = box27938_11_gram0_run0 :=
  box27938_11_gram0_run0_eq

private def box27938_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_11_gram0_run0 0 0 0 7 (115210183657349) false).map Grid.toRows)
private def box27938_11_gram0_left : Option (Grid 12) := box27938_11_gram0_leftRows.map Grid.ofRows
private theorem box27938_11_gram0_left_eq : splitChild? row27938Orientation.signs box27938_11_gram0_run0 0 0 0 7 (115210183657349) false = box27938_11_gram0_left := by decide +kernel

private def box27938_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_11_gram0_run0 0 0 0 7 (115210183657349) true).map Grid.toRows)
private def box27938_11_gram0_right : Option (Grid 12) := box27938_11_gram0_rightRows.map Grid.ofRows
private theorem box27938_11_gram0_right_eq : splitChild? row27938Orientation.signs box27938_11_gram0_run0 0 0 0 7 (115210183657349) true = box27938_11_gram0_right := by decide +kernel

private theorem box27938_11_gram1_run : box27938_11_gram0_left.bind (run row27938Orientation.signs 0 0x0) = box27938_11_gram0_left :=
  run_from_zero row27938Orientation.signs 0 box27938_11_gram0_left

private def box27938_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_11_gram0_left 0 0 1 7 (-86180356310134) false).map Grid.toRows)
private def box27938_11_gram1_left : Option (Grid 12) := box27938_11_gram1_leftRows.map Grid.ofRows
private theorem box27938_11_gram1_left_eq : splitChild? row27938Orientation.signs box27938_11_gram0_left 0 0 1 7 (-86180356310134) false = box27938_11_gram1_left := by decide +kernel

private def box27938_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_11_gram0_left 0 0 1 7 (-86180356310134) true).map Grid.toRows)
private def box27938_11_gram1_right : Option (Grid 12) := box27938_11_gram1_rightRows.map Grid.ofRows
private theorem box27938_11_gram1_right_eq : splitChild? row27938Orientation.signs box27938_11_gram0_left 0 0 1 7 (-86180356310134) true = box27938_11_gram1_right := by decide +kernel

private def box27938_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_11_gram1_left.bind (run row27938Orientation.signs 11 0x312032a721a7a28473a1a8718471a37171a4a1748174))).map Grid.toRows)
private def box27938_11_gram2_run0 : Option (Grid 12) := box27938_11_gram2_run0Rows.map Grid.ofRows
private theorem box27938_11_gram2_run0_eq : (box27938_11_gram1_left.bind (run row27938Orientation.signs 11 0x312032a721a7a28473a1a8718471a37171a4a1748174)) = box27938_11_gram2_run0 := by decide +kernel

private theorem box27938_11_gram2_run : box27938_11_gram1_left.bind (run row27938Orientation.signs 11 0x312032a721a7a28473a1a8718471a37171a4a1748174) = box27938_11_gram2_run0 :=
  box27938_11_gram2_run0_eq

def box27938_11_gram2 : Tree 12 := .close 11 0x312032a721a7a28473a1a8718471a37171a4a1748174
private theorem box27938_11_gram2_checked : box27938_11_gram2.checkToFrom row27938Orientation.signs (fun _ => false) box27938_11_gram1_left = true :=
  Tree.checkToFrom_close_eq box27938_11_gram2_run (by decide +kernel)

private theorem box27938_11_gram3_run : box27938_11_gram1_right.bind (run row27938Orientation.signs 0 0x0) = box27938_11_gram1_right :=
  run_from_zero row27938Orientation.signs 0 box27938_11_gram1_right

private def box27938_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_11_gram1_right 0 0 0 7 (71446237879838) false).map Grid.toRows)
private def box27938_11_gram3_left : Option (Grid 12) := box27938_11_gram3_leftRows.map Grid.ofRows
private theorem box27938_11_gram3_left_eq : splitChild? row27938Orientation.signs box27938_11_gram1_right 0 0 0 7 (71446237879838) false = box27938_11_gram3_left := by decide +kernel

private def box27938_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_11_gram1_right 0 0 0 7 (71446237879838) true).map Grid.toRows)
private def box27938_11_gram3_right : Option (Grid 12) := box27938_11_gram3_rightRows.map Grid.ofRows
private theorem box27938_11_gram3_right_eq : splitChild? row27938Orientation.signs box27938_11_gram1_right 0 0 0 7 (71446237879838) true = box27938_11_gram3_right := by decide +kernel

private def box27938_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_11_gram3_left.bind (run row27938Orientation.signs 8 0x94314321213043204370327091707310))).map Grid.toRows)
private def box27938_11_gram4_run0 : Option (Grid 12) := box27938_11_gram4_run0Rows.map Grid.ofRows
private theorem box27938_11_gram4_run0_eq : (box27938_11_gram3_left.bind (run row27938Orientation.signs 8 0x94314321213043204370327091707310)) = box27938_11_gram4_run0 := by decide +kernel

private theorem box27938_11_gram4_run : box27938_11_gram3_left.bind (run row27938Orientation.signs 8 0x94314321213043204370327091707310) = box27938_11_gram4_run0 :=
  box27938_11_gram4_run0_eq

def box27938_11_gram4 : Tree 12 := .close 8 0x94314321213043204370327091707310
private theorem box27938_11_gram4_checked : box27938_11_gram4.checkToFrom row27938Orientation.signs (fun _ => false) box27938_11_gram3_left = true :=
  Tree.checkToFrom_close_eq box27938_11_gram4_run (by decide +kernel)

private def box27938_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_11_gram3_right.bind (run row27938Orientation.signs 6 0x769096409460216060426072))).map Grid.toRows)
private def box27938_11_gram5_run0 : Option (Grid 12) := box27938_11_gram5_run0Rows.map Grid.ofRows
private theorem box27938_11_gram5_run0_eq : (box27938_11_gram3_right.bind (run row27938Orientation.signs 6 0x769096409460216060426072)) = box27938_11_gram5_run0 := by decide +kernel

private theorem box27938_11_gram5_run : box27938_11_gram3_right.bind (run row27938Orientation.signs 6 0x769096409460216060426072) = box27938_11_gram5_run0 :=
  box27938_11_gram5_run0_eq

private def box27938_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_11_gram5_run0 0 0 1 7 (-56931324206231) false).map Grid.toRows)
private def box27938_11_gram5_left : Option (Grid 12) := box27938_11_gram5_leftRows.map Grid.ofRows
private theorem box27938_11_gram5_left_eq : splitChild? row27938Orientation.signs box27938_11_gram5_run0 0 0 1 7 (-56931324206231) false = box27938_11_gram5_left := by decide +kernel

private def box27938_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_11_gram5_run0 0 0 1 7 (-56931324206231) true).map Grid.toRows)
private def box27938_11_gram5_right : Option (Grid 12) := box27938_11_gram5_rightRows.map Grid.ofRows
private theorem box27938_11_gram5_right_eq : splitChild? row27938Orientation.signs box27938_11_gram5_run0 0 0 1 7 (-56931324206231) true = box27938_11_gram5_right := by decide +kernel

private def box27938_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_11_gram5_left.bind (run row27938Orientation.signs 12 0x763263717631732121606320321061a721a7a284a1748471))).map Grid.toRows)
private def box27938_11_gram6_run0 : Option (Grid 12) := box27938_11_gram6_run0Rows.map Grid.ofRows
private theorem box27938_11_gram6_run0_eq : (box27938_11_gram5_left.bind (run row27938Orientation.signs 12 0x763263717631732121606320321061a721a7a284a1748471)) = box27938_11_gram6_run0 := by decide +kernel

private theorem box27938_11_gram6_run : box27938_11_gram5_left.bind (run row27938Orientation.signs 12 0x763263717631732121606320321061a721a7a284a1748471) = box27938_11_gram6_run0 :=
  box27938_11_gram6_run0_eq

def box27938_11_gram6 : Tree 12 := .close 12 0x763263717631732121606320321061a721a7a284a1748471
private theorem box27938_11_gram6_checked : box27938_11_gram6.checkToFrom row27938Orientation.signs (fun _ => false) box27938_11_gram5_left = true :=
  Tree.checkToFrom_close_eq box27938_11_gram6_run (by decide +kernel)

private def box27938_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_11_gram5_right.bind (run row27938Orientation.signs 11 0x43214360634021306310637143713270612073103210))).map Grid.toRows)
private def box27938_11_gram7_run0 : Option (Grid 12) := box27938_11_gram7_run0Rows.map Grid.ofRows
private theorem box27938_11_gram7_run0_eq : (box27938_11_gram5_right.bind (run row27938Orientation.signs 11 0x43214360634021306310637143713270612073103210)) = box27938_11_gram7_run0 := by decide +kernel

private theorem box27938_11_gram7_run : box27938_11_gram5_right.bind (run row27938Orientation.signs 11 0x43214360634021306310637143713270612073103210) = box27938_11_gram7_run0 :=
  box27938_11_gram7_run0_eq

def box27938_11_gram7 : Tree 12 := .close 11 0x43214360634021306310637143713270612073103210
private theorem box27938_11_gram7_checked : box27938_11_gram7.checkToFrom row27938Orientation.signs (fun _ => false) box27938_11_gram5_right = true :=
  Tree.checkToFrom_close_eq box27938_11_gram7_run (by decide +kernel)

def box27938_11_gram5 : Tree 12 := .split 6 0x769096409460216060426072 1 7 (-56931324206231) box27938_11_gram6 box27938_11_gram7
private theorem box27938_11_gram5_checked : box27938_11_gram5.checkToFrom row27938Orientation.signs (fun _ => false) box27938_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box27938_11_gram5_run box27938_11_gram5_left_eq box27938_11_gram5_right_eq box27938_11_gram6_checked box27938_11_gram7_checked

def box27938_11_gram3 : Tree 12 := .split 0 0x0 0 7 (71446237879838) box27938_11_gram4 box27938_11_gram5
private theorem box27938_11_gram3_checked : box27938_11_gram3.checkToFrom row27938Orientation.signs (fun _ => false) box27938_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box27938_11_gram3_run box27938_11_gram3_left_eq box27938_11_gram3_right_eq box27938_11_gram4_checked box27938_11_gram5_checked

def box27938_11_gram1 : Tree 12 := .split 0 0x0 1 7 (-86180356310134) box27938_11_gram2 box27938_11_gram3
private theorem box27938_11_gram1_checked : box27938_11_gram1.checkToFrom row27938Orientation.signs (fun _ => false) box27938_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box27938_11_gram1_run box27938_11_gram1_left_eq box27938_11_gram1_right_eq box27938_11_gram2_checked box27938_11_gram3_checked

private def box27938_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_11_gram0_right.bind (run row27938Orientation.signs 9 0x964021303210827194602160604260727130))).map Grid.toRows)
private def box27938_11_gram8_run0 : Option (Grid 12) := box27938_11_gram8_run0Rows.map Grid.ofRows
private theorem box27938_11_gram8_run0_eq : (box27938_11_gram0_right.bind (run row27938Orientation.signs 9 0x964021303210827194602160604260727130)) = box27938_11_gram8_run0 := by decide +kernel

private theorem box27938_11_gram8_run : box27938_11_gram0_right.bind (run row27938Orientation.signs 9 0x964021303210827194602160604260727130) = box27938_11_gram8_run0 :=
  box27938_11_gram8_run0_eq

private def box27938_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_11_gram8_run0 0 0 1 7 (-76116000770941) false).map Grid.toRows)
private def box27938_11_gram8_left : Option (Grid 12) := box27938_11_gram8_leftRows.map Grid.ofRows
private theorem box27938_11_gram8_left_eq : splitChild? row27938Orientation.signs box27938_11_gram8_run0 0 0 1 7 (-76116000770941) false = box27938_11_gram8_left := by decide +kernel

private def box27938_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_11_gram8_run0 0 0 1 7 (-76116000770941) true).map Grid.toRows)
private def box27938_11_gram8_right : Option (Grid 12) := box27938_11_gram8_rightRows.map Grid.ofRows
private theorem box27938_11_gram8_right_eq : splitChild? row27938Orientation.signs box27938_11_gram8_run0 0 0 1 7 (-76116000770941) true = box27938_11_gram8_right := by decide +kernel

private def box27938_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_11_gram8_left.bind (run row27938Orientation.signs 13 0xa130a310a174a072a281a371a0717031731071a4a17481748271))).map Grid.toRows)
private def box27938_11_gram9_run0 : Option (Grid 12) := box27938_11_gram9_run0Rows.map Grid.ofRows
private theorem box27938_11_gram9_run0_eq : (box27938_11_gram8_left.bind (run row27938Orientation.signs 13 0xa130a310a174a072a281a371a0717031731071a4a17481748271)) = box27938_11_gram9_run0 := by decide +kernel

private theorem box27938_11_gram9_run : box27938_11_gram8_left.bind (run row27938Orientation.signs 13 0xa130a310a174a072a281a371a0717031731071a4a17481748271) = box27938_11_gram9_run0 :=
  box27938_11_gram9_run0_eq

def box27938_11_gram9 : Tree 12 := .close 13 0xa130a310a174a072a281a371a0717031731071a4a17481748271
private theorem box27938_11_gram9_checked : box27938_11_gram9.checkToFrom row27938Orientation.signs (fun _ => false) box27938_11_gram8_left = true :=
  Tree.checkToFrom_close_eq box27938_11_gram9_run (by decide +kernel)

private def box27938_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_11_gram8_right.bind (run row27938Orientation.signs 5 0x6310a174213061203210))).map Grid.toRows)
private def box27938_11_gram10_run0 : Option (Grid 12) := box27938_11_gram10_run0Rows.map Grid.ofRows
private theorem box27938_11_gram10_run0_eq : (box27938_11_gram8_right.bind (run row27938Orientation.signs 5 0x6310a174213061203210)) = box27938_11_gram10_run0 := by decide +kernel

private theorem box27938_11_gram10_run : box27938_11_gram8_right.bind (run row27938Orientation.signs 5 0x6310a174213061203210) = box27938_11_gram10_run0 :=
  box27938_11_gram10_run0_eq

private def box27938_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_11_gram10_run0 0 0 0 7 (158974129434860) false).map Grid.toRows)
private def box27938_11_gram10_left : Option (Grid 12) := box27938_11_gram10_leftRows.map Grid.ofRows
private theorem box27938_11_gram10_left_eq : splitChild? row27938Orientation.signs box27938_11_gram10_run0 0 0 0 7 (158974129434860) false = box27938_11_gram10_left := by decide +kernel

private def box27938_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_11_gram10_run0 0 0 0 7 (158974129434860) true).map Grid.toRows)
private def box27938_11_gram10_right : Option (Grid 12) := box27938_11_gram10_rightRows.map Grid.ofRows
private theorem box27938_11_gram10_right_eq : splitChild? row27938Orientation.signs box27938_11_gram10_run0 0 0 0 7 (158974129434860) true = box27938_11_gram10_right := by decide +kernel

private def box27938_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_11_gram10_left.bind (run row27938Orientation.signs 2 0xa0728072))).map Grid.toRows)
private def box27938_11_gram11_run0 : Option (Grid 12) := box27938_11_gram11_run0Rows.map Grid.ofRows
private theorem box27938_11_gram11_run0_eq : (box27938_11_gram10_left.bind (run row27938Orientation.signs 2 0xa0728072)) = box27938_11_gram11_run0 := by decide +kernel

private theorem box27938_11_gram11_run : box27938_11_gram10_left.bind (run row27938Orientation.signs 2 0xa0728072) = box27938_11_gram11_run0 :=
  box27938_11_gram11_run0_eq

private def box27938_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_11_gram11_run0 0 0 1 7 (-51899146436635) false).map Grid.toRows)
private def box27938_11_gram11_left : Option (Grid 12) := box27938_11_gram11_leftRows.map Grid.ofRows
private theorem box27938_11_gram11_left_eq : splitChild? row27938Orientation.signs box27938_11_gram11_run0 0 0 1 7 (-51899146436635) false = box27938_11_gram11_left := by decide +kernel

private def box27938_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_11_gram11_run0 0 0 1 7 (-51899146436635) true).map Grid.toRows)
private def box27938_11_gram11_right : Option (Grid 12) := box27938_11_gram11_rightRows.map Grid.ofRows
private theorem box27938_11_gram11_right_eq : splitChild? row27938Orientation.signs box27938_11_gram11_run0 0 0 1 7 (-51899146436635) true = box27938_11_gram11_right := by decide +kernel

private def box27938_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_11_gram11_left.bind (run row27938Orientation.signs 18 0x9072973273a132a1a371a321927092302130a310321021a792a6a2848274a1748471a071))).map Grid.toRows)
private def box27938_11_gram12_run0 : Option (Grid 12) := box27938_11_gram12_run0Rows.map Grid.ofRows
private theorem box27938_11_gram12_run0_eq : (box27938_11_gram11_left.bind (run row27938Orientation.signs 18 0x9072973273a132a1a371a321927092302130a310321021a792a6a2848274a1748471a071)) = box27938_11_gram12_run0 := by decide +kernel

private theorem box27938_11_gram12_run : box27938_11_gram11_left.bind (run row27938Orientation.signs 18 0x9072973273a132a1a371a321927092302130a310321021a792a6a2848274a1748471a071) = box27938_11_gram12_run0 :=
  box27938_11_gram12_run0_eq

def box27938_11_gram12 : Tree 12 := .close 18 0x9072973273a132a1a371a321927092302130a310321021a792a6a2848274a1748471a071
private theorem box27938_11_gram12_checked : box27938_11_gram12.checkToFrom row27938Orientation.signs (fun _ => false) box27938_11_gram11_left = true :=
  Tree.checkToFrom_close_eq box27938_11_gram12_run (by decide +kernel)

private def box27938_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_11_gram11_right.bind (run row27938Orientation.signs 1 0xa174))).map Grid.toRows)
private def box27938_11_gram13_run0 : Option (Grid 12) := box27938_11_gram13_run0Rows.map Grid.ofRows
private theorem box27938_11_gram13_run0_eq : (box27938_11_gram11_right.bind (run row27938Orientation.signs 1 0xa174)) = box27938_11_gram13_run0 := by decide +kernel

private theorem box27938_11_gram13_run : box27938_11_gram11_right.bind (run row27938Orientation.signs 1 0xa174) = box27938_11_gram13_run0 :=
  box27938_11_gram13_run0_eq

private def box27938_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_11_gram13_run0 0 0 0 7 (137092156546104) false).map Grid.toRows)
private def box27938_11_gram13_left : Option (Grid 12) := box27938_11_gram13_leftRows.map Grid.ofRows
private theorem box27938_11_gram13_left_eq : splitChild? row27938Orientation.signs box27938_11_gram13_run0 0 0 0 7 (137092156546104) false = box27938_11_gram13_left := by decide +kernel

private def box27938_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_11_gram13_run0 0 0 0 7 (137092156546104) true).map Grid.toRows)
private def box27938_11_gram13_right : Option (Grid 12) := box27938_11_gram13_rightRows.map Grid.ofRows
private theorem box27938_11_gram13_right_eq : splitChild? row27938Orientation.signs box27938_11_gram13_run0 0 0 0 7 (137092156546104) true = box27938_11_gram13_right := by decide +kernel

private def box27938_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_11_gram13_left.bind (run row27938Orientation.signs 6 0x406360726371437176907310))).map Grid.toRows)
private def box27938_11_gram14_run0 : Option (Grid 12) := box27938_11_gram14_run0Rows.map Grid.ofRows
private theorem box27938_11_gram14_run0_eq : (box27938_11_gram13_left.bind (run row27938Orientation.signs 6 0x406360726371437176907310)) = box27938_11_gram14_run0 := by decide +kernel

private theorem box27938_11_gram14_run : box27938_11_gram13_left.bind (run row27938Orientation.signs 6 0x406360726371437176907310) = box27938_11_gram14_run0 :=
  box27938_11_gram14_run0_eq

def box27938_11_gram14 : Tree 12 := .close 6 0x406360726371437176907310
private theorem box27938_11_gram14_checked : box27938_11_gram14.checkToFrom row27938Orientation.signs (fun _ => false) box27938_11_gram13_left = true :=
  Tree.checkToFrom_close_eq box27938_11_gram14_run (by decide +kernel)

private def box27938_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_11_gram13_right.bind (run row27938Orientation.signs 13 0x9072927092a6a28196a0827021303210a0728072a281a0718270))).map Grid.toRows)
private def box27938_11_gram15_run0 : Option (Grid 12) := box27938_11_gram15_run0Rows.map Grid.ofRows
private theorem box27938_11_gram15_run0_eq : (box27938_11_gram13_right.bind (run row27938Orientation.signs 13 0x9072927092a6a28196a0827021303210a0728072a281a0718270)) = box27938_11_gram15_run0 := by decide +kernel

private theorem box27938_11_gram15_run : box27938_11_gram13_right.bind (run row27938Orientation.signs 13 0x9072927092a6a28196a0827021303210a0728072a281a0718270) = box27938_11_gram15_run0 :=
  box27938_11_gram15_run0_eq

def box27938_11_gram15 : Tree 12 := .close 13 0x9072927092a6a28196a0827021303210a0728072a281a0718270
private theorem box27938_11_gram15_checked : box27938_11_gram15.checkToFrom row27938Orientation.signs (fun _ => false) box27938_11_gram13_right = true :=
  Tree.checkToFrom_close_eq box27938_11_gram15_run (by decide +kernel)

def box27938_11_gram13 : Tree 12 := .split 1 0xa174 0 7 (137092156546104) box27938_11_gram14 box27938_11_gram15
private theorem box27938_11_gram13_checked : box27938_11_gram13.checkToFrom row27938Orientation.signs (fun _ => false) box27938_11_gram11_right = true :=
  Tree.checkToFrom_split_eq box27938_11_gram13_run box27938_11_gram13_left_eq box27938_11_gram13_right_eq box27938_11_gram14_checked box27938_11_gram15_checked

def box27938_11_gram11 : Tree 12 := .split 2 0xa0728072 1 7 (-51899146436635) box27938_11_gram12 box27938_11_gram13
private theorem box27938_11_gram11_checked : box27938_11_gram11.checkToFrom row27938Orientation.signs (fun _ => false) box27938_11_gram10_left = true :=
  Tree.checkToFrom_split_eq box27938_11_gram11_run box27938_11_gram11_left_eq box27938_11_gram11_right_eq box27938_11_gram12_checked box27938_11_gram13_checked

private def box27938_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_11_gram10_right.bind (run row27938Orientation.signs 2 0x82708071))).map Grid.toRows)
private def box27938_11_gram16_run0 : Option (Grid 12) := box27938_11_gram16_run0Rows.map Grid.ofRows
private theorem box27938_11_gram16_run0_eq : (box27938_11_gram10_right.bind (run row27938Orientation.signs 2 0x82708071)) = box27938_11_gram16_run0 := by decide +kernel

private theorem box27938_11_gram16_run : box27938_11_gram10_right.bind (run row27938Orientation.signs 2 0x82708071) = box27938_11_gram16_run0 :=
  box27938_11_gram16_run0_eq

private def box27938_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_11_gram16_run0 0 0 1 7 (-51899146436635) false).map Grid.toRows)
private def box27938_11_gram16_left : Option (Grid 12) := box27938_11_gram16_leftRows.map Grid.ofRows
private theorem box27938_11_gram16_left_eq : splitChild? row27938Orientation.signs box27938_11_gram16_run0 0 0 1 7 (-51899146436635) false = box27938_11_gram16_left := by decide +kernel

private def box27938_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27938Orientation.signs box27938_11_gram16_run0 0 0 1 7 (-51899146436635) true).map Grid.toRows)
private def box27938_11_gram16_right : Option (Grid 12) := box27938_11_gram16_rightRows.map Grid.ofRows
private theorem box27938_11_gram16_right_eq : splitChild? row27938Orientation.signs box27938_11_gram16_run0 0 0 1 7 (-51899146436635) true = box27938_11_gram16_right := by decide +kernel

private def box27938_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_11_gram16_left.bind (run row27938Orientation.signs 1 0x7210))).map Grid.toRows)
private def box27938_11_gram17_run0 : Option (Grid 12) := box27938_11_gram17_run0Rows.map Grid.ofRows
private theorem box27938_11_gram17_run0_eq : (box27938_11_gram16_left.bind (run row27938Orientation.signs 1 0x7210)) = box27938_11_gram17_run0 := by decide +kernel

private theorem box27938_11_gram17_run : box27938_11_gram16_left.bind (run row27938Orientation.signs 1 0x7210) = box27938_11_gram17_run0 :=
  box27938_11_gram17_run0_eq

def box27938_11_gram17 : Tree 12 := .close 1 0x7210
private theorem box27938_11_gram17_checked : box27938_11_gram17.checkToFrom row27938Orientation.signs (fun _ => false) box27938_11_gram16_left = true :=
  Tree.checkToFrom_close_eq box27938_11_gram17_run (by decide +kernel)

private def box27938_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27938_11_gram16_right.bind (run row27938Orientation.signs 20 0x1074709292409230321021a792a6a28182712130321021a7a2812130321021a7a284a17484714071))).map Grid.toRows)
private def box27938_11_gram18_run0 : Option (Grid 12) := box27938_11_gram18_run0Rows.map Grid.ofRows
private theorem box27938_11_gram18_run0_eq : (box27938_11_gram16_right.bind (run row27938Orientation.signs 20 0x1074709292409230321021a792a6a28182712130321021a7a2812130321021a7a284a17484714071)) = box27938_11_gram18_run0 := by decide +kernel

private theorem box27938_11_gram18_run : box27938_11_gram16_right.bind (run row27938Orientation.signs 20 0x1074709292409230321021a792a6a28182712130321021a7a2812130321021a7a284a17484714071) = box27938_11_gram18_run0 :=
  box27938_11_gram18_run0_eq

def box27938_11_gram18 : Tree 12 := .close 20 0x1074709292409230321021a792a6a28182712130321021a7a2812130321021a7a284a17484714071
private theorem box27938_11_gram18_checked : box27938_11_gram18.checkToFrom row27938Orientation.signs (fun _ => false) box27938_11_gram16_right = true :=
  Tree.checkToFrom_close_eq box27938_11_gram18_run (by decide +kernel)

def box27938_11_gram16 : Tree 12 := .split 2 0x82708071 1 7 (-51899146436635) box27938_11_gram17 box27938_11_gram18
private theorem box27938_11_gram16_checked : box27938_11_gram16.checkToFrom row27938Orientation.signs (fun _ => false) box27938_11_gram10_right = true :=
  Tree.checkToFrom_split_eq box27938_11_gram16_run box27938_11_gram16_left_eq box27938_11_gram16_right_eq box27938_11_gram17_checked box27938_11_gram18_checked

def box27938_11_gram10 : Tree 12 := .split 5 0x6310a174213061203210 0 7 (158974129434860) box27938_11_gram11 box27938_11_gram16
private theorem box27938_11_gram10_checked : box27938_11_gram10.checkToFrom row27938Orientation.signs (fun _ => false) box27938_11_gram8_right = true :=
  Tree.checkToFrom_split_eq box27938_11_gram10_run box27938_11_gram10_left_eq box27938_11_gram10_right_eq box27938_11_gram11_checked box27938_11_gram16_checked

def box27938_11_gram8 : Tree 12 := .split 9 0x964021303210827194602160604260727130 1 7 (-76116000770941) box27938_11_gram9 box27938_11_gram10
private theorem box27938_11_gram8_checked : box27938_11_gram8.checkToFrom row27938Orientation.signs (fun _ => false) box27938_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box27938_11_gram8_run box27938_11_gram8_left_eq box27938_11_gram8_right_eq box27938_11_gram9_checked box27938_11_gram10_checked

def box27938_11_gram0 : Tree 12 := .split 8 0x32107184a26491537642704221303210 0 7 (115210183657349) box27938_11_gram1 box27938_11_gram8
private theorem box27938_11_gram0_checked : box27938_11_gram0.checkToFrom row27938Orientation.signs (fun _ => false) box27938_11_start = true :=
  Tree.checkToFrom_split_eq box27938_11_gram0_run box27938_11_gram0_left_eq box27938_11_gram0_right_eq box27938_11_gram1_checked box27938_11_gram8_checked

def box27938_11 : CoherenceTree 12 := .box box27938_11_gram0

theorem box27938_11_checked : box27938_11.withAngles row27938Pattern row27938Orientation.signs row27938Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27938Pattern) (s := row27938Orientation.signs) (cuts := row27938Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box27938_11_gram0)
    box27938_11_start_eq box27938_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
