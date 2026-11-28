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
private def box12112_25_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram221_right.bind (run row12112Orientation.signs 2 0x72832130))).map Grid.toRows)
private def box12112_25_gram329_run0 : Option (Grid 12) := box12112_25_gram329_run0Rows.map Grid.ofRows
private theorem box12112_25_gram329_run0_eq : (box12112_25_gram221_right.bind (run row12112Orientation.signs 2 0x72832130)) = box12112_25_gram329_run0 := by decide +kernel

private theorem box12112_25_gram329_run : box12112_25_gram221_right.bind (run row12112Orientation.signs 2 0x72832130) = box12112_25_gram329_run0 :=
  box12112_25_gram329_run0_eq

private def box12112_25_gram329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram329_run0 0 0 3 6 (-3928857833464) false).map Grid.toRows)
private def box12112_25_gram329_left : Option (Grid 12) := box12112_25_gram329_leftRows.map Grid.ofRows
private theorem box12112_25_gram329_left_eq : splitChild? row12112Orientation.signs box12112_25_gram329_run0 0 0 3 6 (-3928857833464) false = box12112_25_gram329_left := by decide +kernel

private def box12112_25_gram329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram329_run0 0 0 3 6 (-3928857833464) true).map Grid.toRows)
private def box12112_25_gram329_right : Option (Grid 12) := box12112_25_gram329_rightRows.map Grid.ofRows
private theorem box12112_25_gram329_right_eq : splitChild? row12112Orientation.signs box12112_25_gram329_run0 0 0 3 6 (-3928857833464) true = box12112_25_gram329_right := by decide +kernel

private def box12112_25_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram329_left.bind (run row12112Orientation.signs 11 0x93625132927151635120867372635063653261326032))).map Grid.toRows)
private def box12112_25_gram330_run0 : Option (Grid 12) := box12112_25_gram330_run0Rows.map Grid.ofRows
private theorem box12112_25_gram330_run0_eq : (box12112_25_gram329_left.bind (run row12112Orientation.signs 11 0x93625132927151635120867372635063653261326032)) = box12112_25_gram330_run0 := by decide +kernel

private theorem box12112_25_gram330_run : box12112_25_gram329_left.bind (run row12112Orientation.signs 11 0x93625132927151635120867372635063653261326032) = box12112_25_gram330_run0 :=
  box12112_25_gram330_run0_eq

private def box12112_25_gram330_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram330_run0 0 0 2 8 (-140544712837055) false).map Grid.toRows)
private def box12112_25_gram330_left : Option (Grid 12) := box12112_25_gram330_leftRows.map Grid.ofRows
private theorem box12112_25_gram330_left_eq : splitChild? row12112Orientation.signs box12112_25_gram330_run0 0 0 2 8 (-140544712837055) false = box12112_25_gram330_left := by decide +kernel

private def box12112_25_gram330_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram330_run0 0 0 2 8 (-140544712837055) true).map Grid.toRows)
private def box12112_25_gram330_right : Option (Grid 12) := box12112_25_gram330_rightRows.map Grid.ofRows
private theorem box12112_25_gram330_right_eq : splitChild? row12112Orientation.signs box12112_25_gram330_run0 0 0 2 8 (-140544712837055) true = box12112_25_gram330_right := by decide +kernel

private def box12112_25_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram330_left.bind (run row12112Orientation.signs 10 0x8032829692869271728391837183815286328132))).map Grid.toRows)
private def box12112_25_gram331_run0 : Option (Grid 12) := box12112_25_gram331_run0Rows.map Grid.ofRows
private theorem box12112_25_gram331_run0_eq : (box12112_25_gram330_left.bind (run row12112Orientation.signs 10 0x8032829692869271728391837183815286328132)) = box12112_25_gram331_run0 := by decide +kernel

private theorem box12112_25_gram331_run : box12112_25_gram330_left.bind (run row12112Orientation.signs 10 0x8032829692869271728391837183815286328132) = box12112_25_gram331_run0 :=
  box12112_25_gram331_run0_eq

def box12112_25_gram331 : Tree 12 := .close 10 0x8032829692869271728391837183815286328132
private theorem box12112_25_gram331_checked : box12112_25_gram331.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram330_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram331_run (by decide +kernel)

private theorem box12112_25_gram332_run : box12112_25_gram330_right.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram330_right :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram330_right

private def box12112_25_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram330_right 0 0 2 3 (65117759929233) false).map Grid.toRows)
private def box12112_25_gram332_left : Option (Grid 12) := box12112_25_gram332_leftRows.map Grid.ofRows
private theorem box12112_25_gram332_left_eq : splitChild? row12112Orientation.signs box12112_25_gram330_right 0 0 2 3 (65117759929233) false = box12112_25_gram332_left := by decide +kernel

private def box12112_25_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram330_right 0 0 2 3 (65117759929233) true).map Grid.toRows)
private def box12112_25_gram332_right : Option (Grid 12) := box12112_25_gram332_rightRows.map Grid.ofRows
private theorem box12112_25_gram332_right_eq : splitChild? row12112Orientation.signs box12112_25_gram330_right 0 0 2 3 (65117759929233) true = box12112_25_gram332_right := by decide +kernel

private def box12112_25_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram332_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_25_gram333_run0 : Option (Grid 12) := box12112_25_gram333_run0Rows.map Grid.ofRows
private theorem box12112_25_gram333_run0_eq : (box12112_25_gram332_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_25_gram333_run0 := by decide +kernel

private theorem box12112_25_gram333_run : box12112_25_gram332_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_25_gram333_run0 :=
  box12112_25_gram333_run0_eq

private def box12112_25_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram333_run0 0 0 3 6 (-15735491598025) false).map Grid.toRows)
private def box12112_25_gram333_left : Option (Grid 12) := box12112_25_gram333_leftRows.map Grid.ofRows
private theorem box12112_25_gram333_left_eq : splitChild? row12112Orientation.signs box12112_25_gram333_run0 0 0 3 6 (-15735491598025) false = box12112_25_gram333_left := by decide +kernel

private def box12112_25_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram333_run0 0 0 3 6 (-15735491598025) true).map Grid.toRows)
private def box12112_25_gram333_right : Option (Grid 12) := box12112_25_gram333_rightRows.map Grid.ofRows
private theorem box12112_25_gram333_right_eq : splitChild? row12112Orientation.signs box12112_25_gram333_run0 0 0 3 6 (-15735491598025) true = box12112_25_gram333_right := by decide +kernel

private def box12112_25_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram333_left.bind (run row12112Orientation.signs 4 0x8673726361326032))).map Grid.toRows)
private def box12112_25_gram334_run0 : Option (Grid 12) := box12112_25_gram334_run0Rows.map Grid.ofRows
private theorem box12112_25_gram334_run0_eq : (box12112_25_gram333_left.bind (run row12112Orientation.signs 4 0x8673726361326032)) = box12112_25_gram334_run0 := by decide +kernel

private theorem box12112_25_gram334_run : box12112_25_gram333_left.bind (run row12112Orientation.signs 4 0x8673726361326032) = box12112_25_gram334_run0 :=
  box12112_25_gram334_run0_eq

private def box12112_25_gram334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram334_run0 0 0 2 8 (-129203739988457) false).map Grid.toRows)
private def box12112_25_gram334_left : Option (Grid 12) := box12112_25_gram334_leftRows.map Grid.ofRows
private theorem box12112_25_gram334_left_eq : splitChild? row12112Orientation.signs box12112_25_gram334_run0 0 0 2 8 (-129203739988457) false = box12112_25_gram334_left := by decide +kernel

private def box12112_25_gram334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram334_run0 0 0 2 8 (-129203739988457) true).map Grid.toRows)
private def box12112_25_gram334_right : Option (Grid 12) := box12112_25_gram334_rightRows.map Grid.ofRows
private theorem box12112_25_gram334_right_eq : splitChild? row12112Orientation.signs box12112_25_gram334_run0 0 0 2 8 (-129203739988457) true = box12112_25_gram334_right := by decide +kernel

private def box12112_25_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram334_left.bind (run row12112Orientation.signs 21 0x619881968193918386929362927192867285918371838163869293629271752192867283918386328132))).map Grid.toRows)
private def box12112_25_gram335_run0 : Option (Grid 12) := box12112_25_gram335_run0Rows.map Grid.ofRows
private theorem box12112_25_gram335_run0_eq : (box12112_25_gram334_left.bind (run row12112Orientation.signs 21 0x619881968193918386929362927192867285918371838163869293629271752192867283918386328132)) = box12112_25_gram335_run0 := by decide +kernel

private theorem box12112_25_gram335_run : box12112_25_gram334_left.bind (run row12112Orientation.signs 21 0x619881968193918386929362927192867285918371838163869293629271752192867283918386328132) = box12112_25_gram335_run0 :=
  box12112_25_gram335_run0_eq

def box12112_25_gram335 : Tree 12 := .close 21 0x619881968193918386929362927192867285918371838163869293629271752192867283918386328132
private theorem box12112_25_gram335_checked : box12112_25_gram335.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram334_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram335_run (by decide +kernel)

private def box12112_25_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram334_right.bind (run row12112Orientation.signs 18 0x619464804081403184914391918393629271928691838632813286738173763271327283))).map Grid.toRows)
private def box12112_25_gram336_run0 : Option (Grid 12) := box12112_25_gram336_run0Rows.map Grid.ofRows
private theorem box12112_25_gram336_run0_eq : (box12112_25_gram334_right.bind (run row12112Orientation.signs 18 0x619464804081403184914391918393629271928691838632813286738173763271327283)) = box12112_25_gram336_run0 := by decide +kernel

private theorem box12112_25_gram336_run : box12112_25_gram334_right.bind (run row12112Orientation.signs 18 0x619464804081403184914391918393629271928691838632813286738173763271327283) = box12112_25_gram336_run0 :=
  box12112_25_gram336_run0_eq

def box12112_25_gram336 : Tree 12 := .close 18 0x619464804081403184914391918393629271928691838632813286738173763271327283
private theorem box12112_25_gram336_checked : box12112_25_gram336.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram334_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram336_run (by decide +kernel)

def box12112_25_gram334 : Tree 12 := .split 4 0x8673726361326032 2 8 (-129203739988457) box12112_25_gram335 box12112_25_gram336
private theorem box12112_25_gram334_checked : box12112_25_gram334.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram333_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram334_run box12112_25_gram334_left_eq box12112_25_gram334_right_eq box12112_25_gram335_checked box12112_25_gram336_checked

private def box12112_25_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram333_right.bind (run row12112Orientation.signs 2 0x90626032))).map Grid.toRows)
private def box12112_25_gram337_run0 : Option (Grid 12) := box12112_25_gram337_run0Rows.map Grid.ofRows
private theorem box12112_25_gram337_run0_eq : (box12112_25_gram333_right.bind (run row12112Orientation.signs 2 0x90626032)) = box12112_25_gram337_run0 := by decide +kernel

private theorem box12112_25_gram337_run : box12112_25_gram333_right.bind (run row12112Orientation.signs 2 0x90626032) = box12112_25_gram337_run0 :=
  box12112_25_gram337_run0_eq

private def box12112_25_gram337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram337_run0 0 0 2 8 (-129203739988457) false).map Grid.toRows)
private def box12112_25_gram337_left : Option (Grid 12) := box12112_25_gram337_leftRows.map Grid.ofRows
private theorem box12112_25_gram337_left_eq : splitChild? row12112Orientation.signs box12112_25_gram337_run0 0 0 2 8 (-129203739988457) false = box12112_25_gram337_left := by decide +kernel

private def box12112_25_gram337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram337_run0 0 0 2 8 (-129203739988457) true).map Grid.toRows)
private def box12112_25_gram337_right : Option (Grid 12) := box12112_25_gram337_rightRows.map Grid.ofRows
private theorem box12112_25_gram337_right_eq : splitChild? row12112Orientation.signs box12112_25_gram337_run0 0 0 2 8 (-129203739988457) true = box12112_25_gram337_right := by decide +kernel

private def box12112_25_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram337_left.bind (run row12112Orientation.signs 13 0x7285752171327285752172857063752176837283918386328132))).map Grid.toRows)
private def box12112_25_gram338_run0 : Option (Grid 12) := box12112_25_gram338_run0Rows.map Grid.ofRows
private theorem box12112_25_gram338_run0_eq : (box12112_25_gram337_left.bind (run row12112Orientation.signs 13 0x7285752171327285752172857063752176837283918386328132)) = box12112_25_gram338_run0 := by decide +kernel

private theorem box12112_25_gram338_run : box12112_25_gram337_left.bind (run row12112Orientation.signs 13 0x7285752171327285752172857063752176837283918386328132) = box12112_25_gram338_run0 :=
  box12112_25_gram338_run0_eq

private def box12112_25_gram338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram338_run0 0 0 2 3 (58787297332874) false).map Grid.toRows)
private def box12112_25_gram338_left : Option (Grid 12) := box12112_25_gram338_leftRows.map Grid.ofRows
private theorem box12112_25_gram338_left_eq : splitChild? row12112Orientation.signs box12112_25_gram338_run0 0 0 2 3 (58787297332874) false = box12112_25_gram338_left := by decide +kernel

private def box12112_25_gram338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram338_run0 0 0 2 3 (58787297332874) true).map Grid.toRows)
private def box12112_25_gram338_right : Option (Grid 12) := box12112_25_gram338_rightRows.map Grid.ofRows
private theorem box12112_25_gram338_right_eq : splitChild? row12112Orientation.signs box12112_25_gram338_run0 0 0 2 3 (58787297332874) true = box12112_25_gram338_right := by decide +kernel

private def box12112_25_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram338_left.bind (run row12112Orientation.signs 27 0x849184618690619881969086918393629062907186909286918370639362906286528152805265326132513260325032927190712130))).map Grid.toRows)
private def box12112_25_gram339_run0 : Option (Grid 12) := box12112_25_gram339_run0Rows.map Grid.ofRows
private theorem box12112_25_gram339_run0_eq : (box12112_25_gram338_left.bind (run row12112Orientation.signs 27 0x849184618690619881969086918393629062907186909286918370639362906286528152805265326132513260325032927190712130)) = box12112_25_gram339_run0 := by decide +kernel

private theorem box12112_25_gram339_run : box12112_25_gram338_left.bind (run row12112Orientation.signs 27 0x849184618690619881969086918393629062907186909286918370639362906286528152805265326132513260325032927190712130) = box12112_25_gram339_run0 :=
  box12112_25_gram339_run0_eq

def box12112_25_gram339 : Tree 12 := .close 27 0x849184618690619881969086918393629062907186909286918370639362906286528152805265326132513260325032927190712130
private theorem box12112_25_gram339_checked : box12112_25_gram339.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram338_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram339_run (by decide +kernel)

private def box12112_25_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram338_right.bind (run row12112Orientation.signs 5 0x82969286863292712130))).map Grid.toRows)
private def box12112_25_gram340_run0 : Option (Grid 12) := box12112_25_gram340_run0Rows.map Grid.ofRows
private theorem box12112_25_gram340_run0_eq : (box12112_25_gram338_right.bind (run row12112Orientation.signs 5 0x82969286863292712130)) = box12112_25_gram340_run0 := by decide +kernel

private theorem box12112_25_gram340_run : box12112_25_gram338_right.bind (run row12112Orientation.signs 5 0x82969286863292712130) = box12112_25_gram340_run0 :=
  box12112_25_gram340_run0_eq

def box12112_25_gram340 : Tree 12 := .close 5 0x82969286863292712130
private theorem box12112_25_gram340_checked : box12112_25_gram340.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram338_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram340_run (by decide +kernel)

def box12112_25_gram338 : Tree 12 := .split 13 0x7285752171327285752172857063752176837283918386328132 2 3 (58787297332874) box12112_25_gram339 box12112_25_gram340
private theorem box12112_25_gram338_checked : box12112_25_gram338.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram337_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram338_run box12112_25_gram338_left_eq box12112_25_gram338_right_eq box12112_25_gram339_checked box12112_25_gram340_checked

private def box12112_25_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram337_right.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b372b263b372b276b16586738173763271327283))).map Grid.toRows)
private def box12112_25_gram341_run0 : Option (Grid 12) := box12112_25_gram341_run0Rows.map Grid.ofRows
private theorem box12112_25_gram341_run0_eq : (box12112_25_gram337_right.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b372b263b372b276b16586738173763271327283)) = box12112_25_gram341_run0 := by decide +kernel

private theorem box12112_25_gram341_run : box12112_25_gram337_right.bind (run row12112Orientation.signs 15 0xb263b372b263b372b263b372b263b372b276b16586738173763271327283) = box12112_25_gram341_run0 :=
  box12112_25_gram341_run0_eq

private def box12112_25_gram341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram341_run0 0 0 2 3 (58787297332874) false).map Grid.toRows)
private def box12112_25_gram341_left : Option (Grid 12) := box12112_25_gram341_leftRows.map Grid.ofRows
private theorem box12112_25_gram341_left_eq : splitChild? row12112Orientation.signs box12112_25_gram341_run0 0 0 2 3 (58787297332874) false = box12112_25_gram341_left := by decide +kernel

private def box12112_25_gram341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram341_run0 0 0 2 3 (58787297332874) true).map Grid.toRows)
private def box12112_25_gram341_right : Option (Grid 12) := box12112_25_gram341_rightRows.map Grid.ofRows
private theorem box12112_25_gram341_right_eq : splitChild? row12112Orientation.signs box12112_25_gram341_run0 0 0 2 3 (58787297332874) true = box12112_25_gram341_right := by decide +kernel

private def box12112_25_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram341_left.bind (run row12112Orientation.signs 14 0xb1a5a1949183b56365825382518293628632b1328132513292712130))).map Grid.toRows)
private def box12112_25_gram342_run0 : Option (Grid 12) := box12112_25_gram342_run0Rows.map Grid.ofRows
private theorem box12112_25_gram342_run0_eq : (box12112_25_gram341_left.bind (run row12112Orientation.signs 14 0xb1a5a1949183b56365825382518293628632b1328132513292712130)) = box12112_25_gram342_run0 := by decide +kernel

private theorem box12112_25_gram342_run : box12112_25_gram341_left.bind (run row12112Orientation.signs 14 0xb1a5a1949183b56365825382518293628632b1328132513292712130) = box12112_25_gram342_run0 :=
  box12112_25_gram342_run0_eq

def box12112_25_gram342 : Tree 12 := .close 14 0xb1a5a1949183b56365825382518293628632b1328132513292712130
private theorem box12112_25_gram342_checked : box12112_25_gram342.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram341_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram342_run (by decide +kernel)

private def box12112_25_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram341_right.bind (run row12112Orientation.signs 16 0x21b7b1a5a19472839183b56353825182b3729362653281327132513292712130))).map Grid.toRows)
private def box12112_25_gram343_run0 : Option (Grid 12) := box12112_25_gram343_run0Rows.map Grid.ofRows
private theorem box12112_25_gram343_run0_eq : (box12112_25_gram341_right.bind (run row12112Orientation.signs 16 0x21b7b1a5a19472839183b56353825182b3729362653281327132513292712130)) = box12112_25_gram343_run0 := by decide +kernel

private theorem box12112_25_gram343_run : box12112_25_gram341_right.bind (run row12112Orientation.signs 16 0x21b7b1a5a19472839183b56353825182b3729362653281327132513292712130) = box12112_25_gram343_run0 :=
  box12112_25_gram343_run0_eq

def box12112_25_gram343 : Tree 12 := .close 16 0x21b7b1a5a19472839183b56353825182b3729362653281327132513292712130
private theorem box12112_25_gram343_checked : box12112_25_gram343.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram341_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram343_run (by decide +kernel)

def box12112_25_gram341 : Tree 12 := .split 15 0xb263b372b263b372b263b372b263b372b276b16586738173763271327283 2 3 (58787297332874) box12112_25_gram342 box12112_25_gram343
private theorem box12112_25_gram341_checked : box12112_25_gram341.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram337_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram341_run box12112_25_gram341_left_eq box12112_25_gram341_right_eq box12112_25_gram342_checked box12112_25_gram343_checked

def box12112_25_gram337 : Tree 12 := .split 2 0x90626032 2 8 (-129203739988457) box12112_25_gram338 box12112_25_gram341
private theorem box12112_25_gram337_checked : box12112_25_gram337.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram333_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram337_run box12112_25_gram337_left_eq box12112_25_gram337_right_eq box12112_25_gram338_checked box12112_25_gram341_checked

def box12112_25_gram333 : Tree 12 := .split 1 0x2130 3 6 (-15735491598025) box12112_25_gram334 box12112_25_gram337
private theorem box12112_25_gram333_checked : box12112_25_gram333.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram332_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram333_run box12112_25_gram333_left_eq box12112_25_gram333_right_eq box12112_25_gram334_checked box12112_25_gram337_checked

private def box12112_25_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram332_right.bind (run row12112Orientation.signs 12 0x927172839183718372639362815286328132513292712130))).map Grid.toRows)
private def box12112_25_gram344_run0 : Option (Grid 12) := box12112_25_gram344_run0Rows.map Grid.ofRows
private theorem box12112_25_gram344_run0_eq : (box12112_25_gram332_right.bind (run row12112Orientation.signs 12 0x927172839183718372639362815286328132513292712130)) = box12112_25_gram344_run0 := by decide +kernel

private theorem box12112_25_gram344_run : box12112_25_gram332_right.bind (run row12112Orientation.signs 12 0x927172839183718372639362815286328132513292712130) = box12112_25_gram344_run0 :=
  box12112_25_gram344_run0_eq

private def box12112_25_gram344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram344_run0 0 0 3 6 (-15735491598025) false).map Grid.toRows)
private def box12112_25_gram344_left : Option (Grid 12) := box12112_25_gram344_leftRows.map Grid.ofRows
private theorem box12112_25_gram344_left_eq : splitChild? row12112Orientation.signs box12112_25_gram344_run0 0 0 3 6 (-15735491598025) false = box12112_25_gram344_left := by decide +kernel

private def box12112_25_gram344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram344_run0 0 0 3 6 (-15735491598025) true).map Grid.toRows)
private def box12112_25_gram344_right : Option (Grid 12) := box12112_25_gram344_rightRows.map Grid.ofRows
private theorem box12112_25_gram344_right_eq : splitChild? row12112Orientation.signs box12112_25_gram344_run0 0 0 3 6 (-15735491598025) true = box12112_25_gram344_right := by decide +kernel

private def box12112_25_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram344_left.bind (run row12112Orientation.signs 4 0x8032829692868632))).map Grid.toRows)
private def box12112_25_gram345_run0 : Option (Grid 12) := box12112_25_gram345_run0Rows.map Grid.ofRows
private theorem box12112_25_gram345_run0_eq : (box12112_25_gram344_left.bind (run row12112Orientation.signs 4 0x8032829692868632)) = box12112_25_gram345_run0 := by decide +kernel

private theorem box12112_25_gram345_run : box12112_25_gram344_left.bind (run row12112Orientation.signs 4 0x8032829692868632) = box12112_25_gram345_run0 :=
  box12112_25_gram345_run0_eq

def box12112_25_gram345 : Tree 12 := .close 4 0x8032829692868632
private theorem box12112_25_gram345_checked : box12112_25_gram345.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram344_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram345_run (by decide +kernel)

private def box12112_25_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram344_right.bind (run row12112Orientation.signs 17 0x61988196816386929172928686909071903191837063936292867683867361326032))).map Grid.toRows)
private def box12112_25_gram346_run0 : Option (Grid 12) := box12112_25_gram346_run0Rows.map Grid.ofRows
private theorem box12112_25_gram346_run0_eq : (box12112_25_gram344_right.bind (run row12112Orientation.signs 17 0x61988196816386929172928686909071903191837063936292867683867361326032)) = box12112_25_gram346_run0 := by decide +kernel

private theorem box12112_25_gram346_run : box12112_25_gram344_right.bind (run row12112Orientation.signs 17 0x61988196816386929172928686909071903191837063936292867683867361326032) = box12112_25_gram346_run0 :=
  box12112_25_gram346_run0_eq

def box12112_25_gram346 : Tree 12 := .close 17 0x61988196816386929172928686909071903191837063936292867683867361326032
private theorem box12112_25_gram346_checked : box12112_25_gram346.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram344_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram346_run (by decide +kernel)

def box12112_25_gram344 : Tree 12 := .split 12 0x927172839183718372639362815286328132513292712130 3 6 (-15735491598025) box12112_25_gram345 box12112_25_gram346
private theorem box12112_25_gram344_checked : box12112_25_gram344.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram332_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram344_run box12112_25_gram344_left_eq box12112_25_gram344_right_eq box12112_25_gram345_checked box12112_25_gram346_checked

def box12112_25_gram332 : Tree 12 := .split 0 0x0 2 3 (65117759929233) box12112_25_gram333 box12112_25_gram344
private theorem box12112_25_gram332_checked : box12112_25_gram332.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram330_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram332_run box12112_25_gram332_left_eq box12112_25_gram332_right_eq box12112_25_gram333_checked box12112_25_gram344_checked

def box12112_25_gram330 : Tree 12 := .split 11 0x93625132927151635120867372635063653261326032 2 8 (-140544712837055) box12112_25_gram331 box12112_25_gram332
private theorem box12112_25_gram330_checked : box12112_25_gram330.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram329_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram330_run box12112_25_gram330_left_eq box12112_25_gram330_right_eq box12112_25_gram331_checked box12112_25_gram332_checked

private def box12112_25_gram347_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram329_right.bind (run row12112Orientation.signs 7 0x5132867350635162653261326032))).map Grid.toRows)
private def box12112_25_gram347_run0 : Option (Grid 12) := box12112_25_gram347_run0Rows.map Grid.ofRows
private theorem box12112_25_gram347_run0_eq : (box12112_25_gram329_right.bind (run row12112Orientation.signs 7 0x5132867350635162653261326032)) = box12112_25_gram347_run0 := by decide +kernel

private theorem box12112_25_gram347_run : box12112_25_gram329_right.bind (run row12112Orientation.signs 7 0x5132867350635162653261326032) = box12112_25_gram347_run0 :=
  box12112_25_gram347_run0_eq

private def box12112_25_gram347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram347_run0 0 0 2 8 (-140544712837055) false).map Grid.toRows)
private def box12112_25_gram347_left : Option (Grid 12) := box12112_25_gram347_leftRows.map Grid.ofRows
private theorem box12112_25_gram347_left_eq : splitChild? row12112Orientation.signs box12112_25_gram347_run0 0 0 2 8 (-140544712837055) false = box12112_25_gram347_left := by decide +kernel

private def box12112_25_gram347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram347_run0 0 0 2 8 (-140544712837055) true).map Grid.toRows)
private def box12112_25_gram347_right : Option (Grid 12) := box12112_25_gram347_rightRows.map Grid.ofRows
private theorem box12112_25_gram347_right_eq : splitChild? row12112Orientation.signs box12112_25_gram347_run0 0 0 2 8 (-140544712837055) true = box12112_25_gram347_right := by decide +kernel

private def box12112_25_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram347_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_25_gram348_run0 : Option (Grid 12) := box12112_25_gram348_run0Rows.map Grid.ofRows
private theorem box12112_25_gram348_run0_eq : (box12112_25_gram347_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_25_gram348_run0 := by decide +kernel

private theorem box12112_25_gram348_run : box12112_25_gram347_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_25_gram348_run0 :=
  box12112_25_gram348_run0_eq

private def box12112_25_gram348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram348_run0 0 0 2 3 (65117759929233) false).map Grid.toRows)
private def box12112_25_gram348_left : Option (Grid 12) := box12112_25_gram348_leftRows.map Grid.ofRows
private theorem box12112_25_gram348_left_eq : splitChild? row12112Orientation.signs box12112_25_gram348_run0 0 0 2 3 (65117759929233) false = box12112_25_gram348_left := by decide +kernel

private def box12112_25_gram348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram348_run0 0 0 2 3 (65117759929233) true).map Grid.toRows)
private def box12112_25_gram348_right : Option (Grid 12) := box12112_25_gram348_rightRows.map Grid.ofRows
private theorem box12112_25_gram348_right_eq : splitChild? row12112Orientation.signs box12112_25_gram348_run0 0 0 2 3 (65117759929233) true = box12112_25_gram348_right := by decide +kernel

private def box12112_25_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram348_left.bind (run row12112Orientation.signs 32 0x8196619464818461869084906480619890869071403186907032849143919071903172859183936270329271752192867285728371838152805286328132613251326032503275212130))).map Grid.toRows)
private def box12112_25_gram349_run0 : Option (Grid 12) := box12112_25_gram349_run0Rows.map Grid.ofRows
private theorem box12112_25_gram349_run0_eq : (box12112_25_gram348_left.bind (run row12112Orientation.signs 32 0x8196619464818461869084906480619890869071403186907032849143919071903172859183936270329271752192867285728371838152805286328132613251326032503275212130)) = box12112_25_gram349_run0 := by decide +kernel

private def box12112_25_gram349_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram349_run0.bind (run row12112Orientation.signs 5 0x81966194648184618690))).map Grid.toRows)
private def box12112_25_gram349_run32 : Option (Grid 12) := box12112_25_gram349_run32Rows.map Grid.ofRows
private theorem box12112_25_gram349_run32_eq : (box12112_25_gram349_run0.bind (run row12112Orientation.signs 5 0x81966194648184618690)) = box12112_25_gram349_run32 := by decide +kernel

private theorem box12112_25_gram349_run : box12112_25_gram348_left.bind (run row12112Orientation.signs 37 0x8196619464818461869084906480619890869071403186907032849143919071903172859183936270329271752192867285728371838152805286328132613251326032503275212130) = box12112_25_gram349_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0x8196619464818461869084906480619890869071403186907032849143919071903172859183936270329271752192867285728371838152805286328132613251326032503275212130 box12112_25_gram349_run0_eq (box12112_25_gram349_run32_eq)

def box12112_25_gram349 : Tree 12 := .close 37 0x8196619464818461869084906480619890869071403186907032849143919071903172859183936270329271752192867285728371838152805286328132613251326032503275212130
private theorem box12112_25_gram349_checked : box12112_25_gram349.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram348_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram349_run (by decide +kernel)

private def box12112_25_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram348_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_25_gram350_run0 : Option (Grid 12) := box12112_25_gram350_run0Rows.map Grid.ofRows
private theorem box12112_25_gram350_run0_eq : (box12112_25_gram348_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_25_gram350_run0 := by decide +kernel

private theorem box12112_25_gram350_run : box12112_25_gram348_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_25_gram350_run0 :=
  box12112_25_gram350_run0_eq

def box12112_25_gram350 : Tree 12 := .close 1 0x8032
private theorem box12112_25_gram350_checked : box12112_25_gram350.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram348_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram350_run (by decide +kernel)

def box12112_25_gram348 : Tree 12 := .split 1 0x7283 2 3 (65117759929233) box12112_25_gram349 box12112_25_gram350
private theorem box12112_25_gram348_checked : box12112_25_gram348.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram347_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram348_run box12112_25_gram348_left_eq box12112_25_gram348_right_eq box12112_25_gram349_checked box12112_25_gram350_checked

private theorem box12112_25_gram351_run : box12112_25_gram347_right.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram347_right :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram347_right

private def box12112_25_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram347_right 0 0 2 3 (65117759929233) false).map Grid.toRows)
private def box12112_25_gram351_left : Option (Grid 12) := box12112_25_gram351_leftRows.map Grid.ofRows
private theorem box12112_25_gram351_left_eq : splitChild? row12112Orientation.signs box12112_25_gram347_right 0 0 2 3 (65117759929233) false = box12112_25_gram351_left := by decide +kernel

private def box12112_25_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram347_right 0 0 2 3 (65117759929233) true).map Grid.toRows)
private def box12112_25_gram351_right : Option (Grid 12) := box12112_25_gram351_rightRows.map Grid.ofRows
private theorem box12112_25_gram351_right_eq : splitChild? row12112Orientation.signs box12112_25_gram347_right 0 0 2 3 (65117759929233) true = box12112_25_gram351_right := by decide +kernel

private def box12112_25_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram351_left.bind (run row12112Orientation.signs 9 0x72857521728592717521b162728351322130))).map Grid.toRows)
private def box12112_25_gram352_run0 : Option (Grid 12) := box12112_25_gram352_run0Rows.map Grid.ofRows
private theorem box12112_25_gram352_run0_eq : (box12112_25_gram351_left.bind (run row12112Orientation.signs 9 0x72857521728592717521b162728351322130)) = box12112_25_gram352_run0 := by decide +kernel

private theorem box12112_25_gram352_run : box12112_25_gram351_left.bind (run row12112Orientation.signs 9 0x72857521728592717521b162728351322130) = box12112_25_gram352_run0 :=
  box12112_25_gram352_run0_eq

private def box12112_25_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram352_run0 0 0 3 6 (7877775931097) false).map Grid.toRows)
private def box12112_25_gram352_left : Option (Grid 12) := box12112_25_gram352_leftRows.map Grid.ofRows
private theorem box12112_25_gram352_left_eq : splitChild? row12112Orientation.signs box12112_25_gram352_run0 0 0 3 6 (7877775931097) false = box12112_25_gram352_left := by decide +kernel

private def box12112_25_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram352_run0 0 0 3 6 (7877775931097) true).map Grid.toRows)
private def box12112_25_gram352_right : Option (Grid 12) := box12112_25_gram352_rightRows.map Grid.ofRows
private theorem box12112_25_gram352_right_eq : splitChild? row12112Orientation.signs box12112_25_gram352_run0 0 0 3 6 (7877775931097) true = box12112_25_gram352_right := by decide +kernel

private def box12112_25_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram352_left.bind (run row12112Orientation.signs 3 0x936290626032))).map Grid.toRows)
private def box12112_25_gram353_run0 : Option (Grid 12) := box12112_25_gram353_run0Rows.map Grid.ofRows
private theorem box12112_25_gram353_run0_eq : (box12112_25_gram352_left.bind (run row12112Orientation.signs 3 0x936290626032)) = box12112_25_gram353_run0 := by decide +kernel

private theorem box12112_25_gram353_run : box12112_25_gram352_left.bind (run row12112Orientation.signs 3 0x936290626032) = box12112_25_gram353_run0 :=
  box12112_25_gram353_run0_eq

private def box12112_25_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram353_run0 0 0 2 8 (-129203739988457) false).map Grid.toRows)
private def box12112_25_gram353_left : Option (Grid 12) := box12112_25_gram353_leftRows.map Grid.ofRows
private theorem box12112_25_gram353_left_eq : splitChild? row12112Orientation.signs box12112_25_gram353_run0 0 0 2 8 (-129203739988457) false = box12112_25_gram353_left := by decide +kernel

private def box12112_25_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram353_run0 0 0 2 8 (-129203739988457) true).map Grid.toRows)
private def box12112_25_gram353_right : Option (Grid 12) := box12112_25_gram353_rightRows.map Grid.ofRows
private theorem box12112_25_gram353_right_eq : splitChild? row12112Orientation.signs box12112_25_gram353_run0 0 0 2 8 (-129203739988457) true = box12112_25_gram353_right := by decide +kernel

private def box12112_25_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram353_left.bind (run row12112Orientation.signs 13 0x7285713275217285706375217683728391837183815286328132))).map Grid.toRows)
private def box12112_25_gram354_run0 : Option (Grid 12) := box12112_25_gram354_run0Rows.map Grid.ofRows
private theorem box12112_25_gram354_run0_eq : (box12112_25_gram353_left.bind (run row12112Orientation.signs 13 0x7285713275217285706375217683728391837183815286328132)) = box12112_25_gram354_run0 := by decide +kernel

private theorem box12112_25_gram354_run : box12112_25_gram353_left.bind (run row12112Orientation.signs 13 0x7285713275217285706375217683728391837183815286328132) = box12112_25_gram354_run0 :=
  box12112_25_gram354_run0_eq

private def box12112_25_gram354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram354_run0 0 0 2 3 (58787297332874) false).map Grid.toRows)
private def box12112_25_gram354_left : Option (Grid 12) := box12112_25_gram354_leftRows.map Grid.ofRows
private theorem box12112_25_gram354_left_eq : splitChild? row12112Orientation.signs box12112_25_gram354_run0 0 0 2 3 (58787297332874) false = box12112_25_gram354_left := by decide +kernel

private def box12112_25_gram354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram354_run0 0 0 2 3 (58787297332874) true).map Grid.toRows)
private def box12112_25_gram354_right : Option (Grid 12) := box12112_25_gram354_rightRows.map Grid.ofRows
private theorem box12112_25_gram354_right_eq : splitChild? row12112Orientation.signs box12112_25_gram354_run0 0 0 2 3 (58787297332874) true = box12112_25_gram354_right := by decide +kernel

private def box12112_25_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram354_left.bind (run row12112Orientation.signs 32 0x61946481869064808196908691838163936290628491927190714031869092869183936290627132703243919071869092867283918370639362906286528152805286326532813271326132513260325032927190712130))).map Grid.toRows)
private def box12112_25_gram355_run0 : Option (Grid 12) := box12112_25_gram355_run0Rows.map Grid.ofRows
private theorem box12112_25_gram355_run0_eq : (box12112_25_gram354_left.bind (run row12112Orientation.signs 32 0x61946481869064808196908691838163936290628491927190714031869092869183936290627132703243919071869092867283918370639362906286528152805286326532813271326132513260325032927190712130)) = box12112_25_gram355_run0 := by decide +kernel

private def box12112_25_gram355_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram355_run0.bind (run row12112Orientation.signs 12 0x619464818690648081969086918381639362906284919271))).map Grid.toRows)
private def box12112_25_gram355_run32 : Option (Grid 12) := box12112_25_gram355_run32Rows.map Grid.ofRows
private theorem box12112_25_gram355_run32_eq : (box12112_25_gram355_run0.bind (run row12112Orientation.signs 12 0x619464818690648081969086918381639362906284919271)) = box12112_25_gram355_run32 := by decide +kernel

private theorem box12112_25_gram355_run : box12112_25_gram354_left.bind (run row12112Orientation.signs 44 0x61946481869064808196908691838163936290628491927190714031869092869183936290627132703243919071869092867283918370639362906286528152805286326532813271326132513260325032927190712130) = box12112_25_gram355_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0x61946481869064808196908691838163936290628491927190714031869092869183936290627132703243919071869092867283918370639362906286528152805286326532813271326132513260325032927190712130 box12112_25_gram355_run0_eq (box12112_25_gram355_run32_eq)

def box12112_25_gram355 : Tree 12 := .close 44 0x61946481869064808196908691838163936290628491927190714031869092869183936290627132703243919071869092867283918370639362906286528152805286326532813271326132513260325032927190712130
private theorem box12112_25_gram355_checked : box12112_25_gram355.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram354_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram355_run (by decide +kernel)

private def box12112_25_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram354_right.bind (run row12112Orientation.signs 13 0x6198819691838692936292719286865286326532813261322130))).map Grid.toRows)
private def box12112_25_gram356_run0 : Option (Grid 12) := box12112_25_gram356_run0Rows.map Grid.ofRows
private theorem box12112_25_gram356_run0_eq : (box12112_25_gram354_right.bind (run row12112Orientation.signs 13 0x6198819691838692936292719286865286326532813261322130)) = box12112_25_gram356_run0 := by decide +kernel

private theorem box12112_25_gram356_run : box12112_25_gram354_right.bind (run row12112Orientation.signs 13 0x6198819691838692936292719286865286326532813261322130) = box12112_25_gram356_run0 :=
  box12112_25_gram356_run0_eq

def box12112_25_gram356 : Tree 12 := .close 13 0x6198819691838692936292719286865286326532813261322130
private theorem box12112_25_gram356_checked : box12112_25_gram356.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram354_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram356_run (by decide +kernel)

def box12112_25_gram354 : Tree 12 := .split 13 0x7285713275217285706375217683728391837183815286328132 2 3 (58787297332874) box12112_25_gram355 box12112_25_gram356
private theorem box12112_25_gram354_checked : box12112_25_gram354.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram353_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram354_run box12112_25_gram354_left_eq box12112_25_gram354_right_eq box12112_25_gram355_checked box12112_25_gram356_checked

private def box12112_25_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram353_right.bind (run row12112Orientation.signs 9 0xb263b372b263b372b263b372b26372835382))).map Grid.toRows)
private def box12112_25_gram357_run0 : Option (Grid 12) := box12112_25_gram357_run0Rows.map Grid.ofRows
private theorem box12112_25_gram357_run0_eq : (box12112_25_gram353_right.bind (run row12112Orientation.signs 9 0xb263b372b263b372b263b372b26372835382)) = box12112_25_gram357_run0 := by decide +kernel

private theorem box12112_25_gram357_run : box12112_25_gram353_right.bind (run row12112Orientation.signs 9 0xb263b372b263b372b263b372b26372835382) = box12112_25_gram357_run0 :=
  box12112_25_gram357_run0_eq

private def box12112_25_gram357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram357_run0 0 0 2 3 (58787297332874) false).map Grid.toRows)
private def box12112_25_gram357_left : Option (Grid 12) := box12112_25_gram357_leftRows.map Grid.ofRows
private theorem box12112_25_gram357_left_eq : splitChild? row12112Orientation.signs box12112_25_gram357_run0 0 0 2 3 (58787297332874) false = box12112_25_gram357_left := by decide +kernel

private def box12112_25_gram357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram357_run0 0 0 2 3 (58787297332874) true).map Grid.toRows)
private def box12112_25_gram357_right : Option (Grid 12) := box12112_25_gram357_rightRows.map Grid.ofRows
private theorem box12112_25_gram357_right_eq : splitChild? row12112Orientation.signs box12112_25_gram357_run0 0 0 2 3 (58787297332874) true = box12112_25_gram357_right := by decide +kernel

private def box12112_25_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram357_left.bind (run row12112Orientation.signs 13 0xb1a5a1949183b5635382b37293626532b1328132513292712130))).map Grid.toRows)
private def box12112_25_gram358_run0 : Option (Grid 12) := box12112_25_gram358_run0Rows.map Grid.ofRows
private theorem box12112_25_gram358_run0_eq : (box12112_25_gram357_left.bind (run row12112Orientation.signs 13 0xb1a5a1949183b5635382b37293626532b1328132513292712130)) = box12112_25_gram358_run0 := by decide +kernel

private theorem box12112_25_gram358_run : box12112_25_gram357_left.bind (run row12112Orientation.signs 13 0xb1a5a1949183b5635382b37293626532b1328132513292712130) = box12112_25_gram358_run0 :=
  box12112_25_gram358_run0_eq

def box12112_25_gram358 : Tree 12 := .close 13 0xb1a5a1949183b5635382b37293626532b1328132513292712130
private theorem box12112_25_gram358_checked : box12112_25_gram358.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram357_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram358_run (by decide +kernel)

private def box12112_25_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram357_right.bind (run row12112Orientation.signs 11 0xb1a5a1949183b56393626532b1328132513292712130))).map Grid.toRows)
private def box12112_25_gram359_run0 : Option (Grid 12) := box12112_25_gram359_run0Rows.map Grid.ofRows
private theorem box12112_25_gram359_run0_eq : (box12112_25_gram357_right.bind (run row12112Orientation.signs 11 0xb1a5a1949183b56393626532b1328132513292712130)) = box12112_25_gram359_run0 := by decide +kernel

private theorem box12112_25_gram359_run : box12112_25_gram357_right.bind (run row12112Orientation.signs 11 0xb1a5a1949183b56393626532b1328132513292712130) = box12112_25_gram359_run0 :=
  box12112_25_gram359_run0_eq

def box12112_25_gram359 : Tree 12 := .close 11 0xb1a5a1949183b56393626532b1328132513292712130
private theorem box12112_25_gram359_checked : box12112_25_gram359.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram357_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram359_run (by decide +kernel)

def box12112_25_gram357 : Tree 12 := .split 9 0xb263b372b263b372b263b372b26372835382 2 3 (58787297332874) box12112_25_gram358 box12112_25_gram359
private theorem box12112_25_gram357_checked : box12112_25_gram357.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram353_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram357_run box12112_25_gram357_left_eq box12112_25_gram357_right_eq box12112_25_gram358_checked box12112_25_gram359_checked

def box12112_25_gram353 : Tree 12 := .split 3 0x936290626032 2 8 (-129203739988457) box12112_25_gram354 box12112_25_gram357
private theorem box12112_25_gram353_checked : box12112_25_gram353.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram352_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram353_run box12112_25_gram353_left_eq box12112_25_gram353_right_eq box12112_25_gram354_checked box12112_25_gram357_checked

private theorem box12112_25_gram360_run : box12112_25_gram352_right.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram352_right :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram352_right

private def box12112_25_gram360_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram352_right 0 0 2 8 (-129203739988457) false).map Grid.toRows)
private def box12112_25_gram360_left : Option (Grid 12) := box12112_25_gram360_leftRows.map Grid.ofRows
private theorem box12112_25_gram360_left_eq : splitChild? row12112Orientation.signs box12112_25_gram352_right 0 0 2 8 (-129203739988457) false = box12112_25_gram360_left := by decide +kernel

private def box12112_25_gram360_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram352_right 0 0 2 8 (-129203739988457) true).map Grid.toRows)
private def box12112_25_gram360_right : Option (Grid 12) := box12112_25_gram360_rightRows.map Grid.ofRows
private theorem box12112_25_gram360_right_eq : splitChild? row12112Orientation.signs box12112_25_gram352_right 0 0 2 8 (-129203739988457) true = box12112_25_gram360_right := by decide +kernel

private def box12112_25_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram360_left.bind (run row12112Orientation.signs 32 0x7285b263b3727521b263b37271327285b263b372b263b372b263b372752172859183b263b37293627132927175217285b263b372713275217285b263752172857283718381528132))).map Grid.toRows)
private def box12112_25_gram361_run0 : Option (Grid 12) := box12112_25_gram361_run0Rows.map Grid.ofRows
private theorem box12112_25_gram361_run0_eq : (box12112_25_gram360_left.bind (run row12112Orientation.signs 32 0x7285b263b3727521b263b37271327285b263b372b263b372b263b372752172859183b263b37293627132927175217285b263b372713275217285b263752172857283718381528132)) = box12112_25_gram361_run0 := by decide +kernel

private def box12112_25_gram361_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram361_run0.bind (run row12112Orientation.signs 4 0x7285b263b3727521))).map Grid.toRows)
private def box12112_25_gram361_run32 : Option (Grid 12) := box12112_25_gram361_run32Rows.map Grid.ofRows
private theorem box12112_25_gram361_run32_eq : (box12112_25_gram361_run0.bind (run row12112Orientation.signs 4 0x7285b263b3727521)) = box12112_25_gram361_run32 := by decide +kernel

private theorem box12112_25_gram361_run : box12112_25_gram360_left.bind (run row12112Orientation.signs 36 0x7285b263b3727521b263b37271327285b263b372b263b372b263b372752172859183b263b37293627132927175217285b263b372713275217285b263752172857283718381528132) = box12112_25_gram361_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0x7285b263b3727521b263b37271327285b263b372b263b372b263b372752172859183b263b37293627132927175217285b263b372713275217285b263752172857283718381528132 box12112_25_gram361_run0_eq (box12112_25_gram361_run32_eq)

private def box12112_25_gram361_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram361_run32 0 0 2 3 (58787297332874) false).map Grid.toRows)
private def box12112_25_gram361_left : Option (Grid 12) := box12112_25_gram361_leftRows.map Grid.ofRows
private theorem box12112_25_gram361_left_eq : splitChild? row12112Orientation.signs box12112_25_gram361_run32 0 0 2 3 (58787297332874) false = box12112_25_gram361_left := by decide +kernel

private def box12112_25_gram361_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram361_run32 0 0 2 3 (58787297332874) true).map Grid.toRows)
private def box12112_25_gram361_right : Option (Grid 12) := box12112_25_gram361_rightRows.map Grid.ofRows
private theorem box12112_25_gram361_right_eq : splitChild? row12112Orientation.signs box12112_25_gram361_run32 0 0 2 3 (58787297332874) true = box12112_25_gram361_right := by decide +kernel

private def box12112_25_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram361_left.bind (run row12112Orientation.signs 22 0xb196b1a5b983b873b563b3729362b321b1a5a19472839183b563b263b3726532b13281326132513292712130))).map Grid.toRows)
private def box12112_25_gram362_run0 : Option (Grid 12) := box12112_25_gram362_run0Rows.map Grid.ofRows
private theorem box12112_25_gram362_run0_eq : (box12112_25_gram361_left.bind (run row12112Orientation.signs 22 0xb196b1a5b983b873b563b3729362b321b1a5a19472839183b563b263b3726532b13281326132513292712130)) = box12112_25_gram362_run0 := by decide +kernel

private theorem box12112_25_gram362_run : box12112_25_gram361_left.bind (run row12112Orientation.signs 22 0xb196b1a5b983b873b563b3729362b321b1a5a19472839183b563b263b3726532b13281326132513292712130) = box12112_25_gram362_run0 :=
  box12112_25_gram362_run0_eq

def box12112_25_gram362 : Tree 12 := .close 22 0xb196b1a5b983b873b563b3729362b321b1a5a19472839183b563b263b3726532b13281326132513292712130
private theorem box12112_25_gram362_checked : box12112_25_gram362.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram361_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram362_run (by decide +kernel)

private def box12112_25_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram361_right.bind (run row12112Orientation.signs 32 0xb164b463b432b13264916481436164514321648054ba9183b5634253b3729362b43284914391546142109286b1a57285a19472839183b563b2634253b37293628652815280528632653281326132513260325032927175212130))).map Grid.toRows)
private def box12112_25_gram363_run0 : Option (Grid 12) := box12112_25_gram363_run0Rows.map Grid.ofRows
private theorem box12112_25_gram363_run0_eq : (box12112_25_gram361_right.bind (run row12112Orientation.signs 32 0xb164b463b432b13264916481436164514321648054ba9183b5634253b3729362b43284914391546142109286b1a57285a19472839183b563b2634253b37293628652815280528632653281326132513260325032927175212130)) = box12112_25_gram363_run0 := by decide +kernel

private def box12112_25_gram363_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram363_run0.bind (run row12112Orientation.signs 13 0xb164b463b432b13264916481436164514321648054ba9183b563))).map Grid.toRows)
private def box12112_25_gram363_run32 : Option (Grid 12) := box12112_25_gram363_run32Rows.map Grid.ofRows
private theorem box12112_25_gram363_run32_eq : (box12112_25_gram363_run0.bind (run row12112Orientation.signs 13 0xb164b463b432b13264916481436164514321648054ba9183b563)) = box12112_25_gram363_run32 := by decide +kernel

private theorem box12112_25_gram363_run : box12112_25_gram361_right.bind (run row12112Orientation.signs 45 0xb164b463b432b13264916481436164514321648054ba9183b5634253b3729362b43284914391546142109286b1a57285a19472839183b563b2634253b37293628652815280528632653281326132513260325032927175212130) = box12112_25_gram363_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0xb164b463b432b13264916481436164514321648054ba9183b5634253b3729362b43284914391546142109286b1a57285a19472839183b563b2634253b37293628652815280528632653281326132513260325032927175212130 box12112_25_gram363_run0_eq (box12112_25_gram363_run32_eq)

def box12112_25_gram363 : Tree 12 := .close 45 0xb164b463b432b13264916481436164514321648054ba9183b5634253b3729362b43284914391546142109286b1a57285a19472839183b563b2634253b37293628652815280528632653281326132513260325032927175212130
private theorem box12112_25_gram363_checked : box12112_25_gram363.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram361_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram363_run (by decide +kernel)

def box12112_25_gram361 : Tree 12 := .split 36 0x7285b263b3727521b263b37271327285b263b372b263b372b263b372752172859183b263b37293627132927175217285b263b372713275217285b263752172857283718381528132 2 3 (58787297332874) box12112_25_gram362 box12112_25_gram363
private theorem box12112_25_gram361_checked : box12112_25_gram361.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram360_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram361_run box12112_25_gram361_left_eq box12112_25_gram361_right_eq box12112_25_gram362_checked box12112_25_gram363_checked

private def box12112_25_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram360_right.bind (run row12112Orientation.signs 7 0xb263b372b263b372b26372835382))).map Grid.toRows)
private def box12112_25_gram364_run0 : Option (Grid 12) := box12112_25_gram364_run0Rows.map Grid.ofRows
private theorem box12112_25_gram364_run0_eq : (box12112_25_gram360_right.bind (run row12112Orientation.signs 7 0xb263b372b263b372b26372835382)) = box12112_25_gram364_run0 := by decide +kernel

private theorem box12112_25_gram364_run : box12112_25_gram360_right.bind (run row12112Orientation.signs 7 0xb263b372b263b372b26372835382) = box12112_25_gram364_run0 :=
  box12112_25_gram364_run0_eq

private def box12112_25_gram364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram364_run0 0 0 2 3 (58787297332874) false).map Grid.toRows)
private def box12112_25_gram364_left : Option (Grid 12) := box12112_25_gram364_leftRows.map Grid.ofRows
private theorem box12112_25_gram364_left_eq : splitChild? row12112Orientation.signs box12112_25_gram364_run0 0 0 2 3 (58787297332874) false = box12112_25_gram364_left := by decide +kernel

private def box12112_25_gram364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram364_run0 0 0 2 3 (58787297332874) true).map Grid.toRows)
private def box12112_25_gram364_right : Option (Grid 12) := box12112_25_gram364_rightRows.map Grid.ofRows
private theorem box12112_25_gram364_right_eq : splitChild? row12112Orientation.signs box12112_25_gram364_run0 0 0 2 3 (58787297332874) true = box12112_25_gram364_right := by decide +kernel

private def box12112_25_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram364_left.bind (run row12112Orientation.signs 13 0xb1a5a1949183b5635382b37293626532b1328132513292712130))).map Grid.toRows)
private def box12112_25_gram365_run0 : Option (Grid 12) := box12112_25_gram365_run0Rows.map Grid.ofRows
private theorem box12112_25_gram365_run0_eq : (box12112_25_gram364_left.bind (run row12112Orientation.signs 13 0xb1a5a1949183b5635382b37293626532b1328132513292712130)) = box12112_25_gram365_run0 := by decide +kernel

private theorem box12112_25_gram365_run : box12112_25_gram364_left.bind (run row12112Orientation.signs 13 0xb1a5a1949183b5635382b37293626532b1328132513292712130) = box12112_25_gram365_run0 :=
  box12112_25_gram365_run0_eq

def box12112_25_gram365 : Tree 12 := .close 13 0xb1a5a1949183b5635382b37293626532b1328132513292712130
private theorem box12112_25_gram365_checked : box12112_25_gram365.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram364_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram365_run (by decide +kernel)

private def box12112_25_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram364_right.bind (run row12112Orientation.signs 11 0xb1a5a1949183b56393626532b1328132513292712130))).map Grid.toRows)
private def box12112_25_gram366_run0 : Option (Grid 12) := box12112_25_gram366_run0Rows.map Grid.ofRows
private theorem box12112_25_gram366_run0_eq : (box12112_25_gram364_right.bind (run row12112Orientation.signs 11 0xb1a5a1949183b56393626532b1328132513292712130)) = box12112_25_gram366_run0 := by decide +kernel

private theorem box12112_25_gram366_run : box12112_25_gram364_right.bind (run row12112Orientation.signs 11 0xb1a5a1949183b56393626532b1328132513292712130) = box12112_25_gram366_run0 :=
  box12112_25_gram366_run0_eq

def box12112_25_gram366 : Tree 12 := .close 11 0xb1a5a1949183b56393626532b1328132513292712130
private theorem box12112_25_gram366_checked : box12112_25_gram366.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram364_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram366_run (by decide +kernel)

def box12112_25_gram364 : Tree 12 := .split 7 0xb263b372b263b372b26372835382 2 3 (58787297332874) box12112_25_gram365 box12112_25_gram366
private theorem box12112_25_gram364_checked : box12112_25_gram364.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram360_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram364_run box12112_25_gram364_left_eq box12112_25_gram364_right_eq box12112_25_gram365_checked box12112_25_gram366_checked

def box12112_25_gram360 : Tree 12 := .split 0 0x0 2 8 (-129203739988457) box12112_25_gram361 box12112_25_gram364
private theorem box12112_25_gram360_checked : box12112_25_gram360.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram352_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram360_run box12112_25_gram360_left_eq box12112_25_gram360_right_eq box12112_25_gram361_checked box12112_25_gram364_checked

def box12112_25_gram352 : Tree 12 := .split 9 0x72857521728592717521b162728351322130 3 6 (7877775931097) box12112_25_gram353 box12112_25_gram360
private theorem box12112_25_gram352_checked : box12112_25_gram352.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram351_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram352_run box12112_25_gram352_left_eq box12112_25_gram352_right_eq box12112_25_gram353_checked box12112_25_gram360_checked

private def box12112_25_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram351_right.bind (run row12112Orientation.signs 12 0x728592717521728575217283726342538632813251322130))).map Grid.toRows)
private def box12112_25_gram367_run0 : Option (Grid 12) := box12112_25_gram367_run0Rows.map Grid.ofRows
private theorem box12112_25_gram367_run0_eq : (box12112_25_gram351_right.bind (run row12112Orientation.signs 12 0x728592717521728575217283726342538632813251322130)) = box12112_25_gram367_run0 := by decide +kernel

private theorem box12112_25_gram367_run : box12112_25_gram351_right.bind (run row12112Orientation.signs 12 0x728592717521728575217283726342538632813251322130) = box12112_25_gram367_run0 :=
  box12112_25_gram367_run0_eq

private def box12112_25_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram367_run0 0 0 3 6 (7877775931097) false).map Grid.toRows)
private def box12112_25_gram367_left : Option (Grid 12) := box12112_25_gram367_leftRows.map Grid.ofRows
private theorem box12112_25_gram367_left_eq : splitChild? row12112Orientation.signs box12112_25_gram367_run0 0 0 3 6 (7877775931097) false = box12112_25_gram367_left := by decide +kernel

private def box12112_25_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram367_run0 0 0 3 6 (7877775931097) true).map Grid.toRows)
private def box12112_25_gram367_right : Option (Grid 12) := box12112_25_gram367_rightRows.map Grid.ofRows
private theorem box12112_25_gram367_right_eq : splitChild? row12112Orientation.signs box12112_25_gram367_run0 0 0 3 6 (7877775931097) true = box12112_25_gram367_right := by decide +kernel

private def box12112_25_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram367_left.bind (run row12112Orientation.signs 8 0x70639271768391839362906286326032))).map Grid.toRows)
private def box12112_25_gram368_run0 : Option (Grid 12) := box12112_25_gram368_run0Rows.map Grid.ofRows
private theorem box12112_25_gram368_run0_eq : (box12112_25_gram367_left.bind (run row12112Orientation.signs 8 0x70639271768391839362906286326032)) = box12112_25_gram368_run0 := by decide +kernel

private theorem box12112_25_gram368_run : box12112_25_gram367_left.bind (run row12112Orientation.signs 8 0x70639271768391839362906286326032) = box12112_25_gram368_run0 :=
  box12112_25_gram368_run0_eq

private def box12112_25_gram368_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram368_run0 0 0 2 8 (-129203739988457) false).map Grid.toRows)
private def box12112_25_gram368_left : Option (Grid 12) := box12112_25_gram368_leftRows.map Grid.ofRows
private theorem box12112_25_gram368_left_eq : splitChild? row12112Orientation.signs box12112_25_gram368_run0 0 0 2 8 (-129203739988457) false = box12112_25_gram368_left := by decide +kernel

private def box12112_25_gram368_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram368_run0 0 0 2 8 (-129203739988457) true).map Grid.toRows)
private def box12112_25_gram368_right : Option (Grid 12) := box12112_25_gram368_rightRows.map Grid.ofRows
private theorem box12112_25_gram368_right_eq : splitChild? row12112Orientation.signs box12112_25_gram368_run0 0 0 2 8 (-129203739988457) true = box12112_25_gram368_right := by decide +kernel

private def box12112_25_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram368_left.bind (run row12112Orientation.signs 3 0x829692868632))).map Grid.toRows)
private def box12112_25_gram369_run0 : Option (Grid 12) := box12112_25_gram369_run0Rows.map Grid.ofRows
private theorem box12112_25_gram369_run0_eq : (box12112_25_gram368_left.bind (run row12112Orientation.signs 3 0x829692868632)) = box12112_25_gram369_run0 := by decide +kernel

private theorem box12112_25_gram369_run : box12112_25_gram368_left.bind (run row12112Orientation.signs 3 0x829692868632) = box12112_25_gram369_run0 :=
  box12112_25_gram369_run0_eq

def box12112_25_gram369 : Tree 12 := .close 3 0x829692868632
private theorem box12112_25_gram369_checked : box12112_25_gram369.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram368_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram369_run (by decide +kernel)

private def box12112_25_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram368_right.bind (run row12112Orientation.signs 3 0x907171838152))).map Grid.toRows)
private def box12112_25_gram370_run0 : Option (Grid 12) := box12112_25_gram370_run0Rows.map Grid.ofRows
private theorem box12112_25_gram370_run0_eq : (box12112_25_gram368_right.bind (run row12112Orientation.signs 3 0x907171838152)) = box12112_25_gram370_run0 := by decide +kernel

private theorem box12112_25_gram370_run : box12112_25_gram368_right.bind (run row12112Orientation.signs 3 0x907171838152) = box12112_25_gram370_run0 :=
  box12112_25_gram370_run0_eq

private def box12112_25_gram370_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram370_run0 0 0 2 3 (71448222525592) false).map Grid.toRows)
private def box12112_25_gram370_left : Option (Grid 12) := box12112_25_gram370_leftRows.map Grid.ofRows
private theorem box12112_25_gram370_left_eq : splitChild? row12112Orientation.signs box12112_25_gram370_run0 0 0 2 3 (71448222525592) false = box12112_25_gram370_left := by decide +kernel

private def box12112_25_gram370_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram370_run0 0 0 2 3 (71448222525592) true).map Grid.toRows)
private def box12112_25_gram370_right : Option (Grid 12) := box12112_25_gram370_rightRows.map Grid.ofRows
private theorem box12112_25_gram370_right_eq : splitChild? row12112Orientation.signs box12112_25_gram370_run0 0 0 2 3 (71448222525592) true = box12112_25_gram370_right := by decide +kernel

private def box12112_25_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram370_left.bind (run row12112Orientation.signs 22 0x8610619881968063869291729271928691837183816386907283936290628052863281326132603250322130))).map Grid.toRows)
private def box12112_25_gram371_run0 : Option (Grid 12) := box12112_25_gram371_run0Rows.map Grid.ofRows
private theorem box12112_25_gram371_run0_eq : (box12112_25_gram370_left.bind (run row12112Orientation.signs 22 0x8610619881968063869291729271928691837183816386907283936290628052863281326132603250322130)) = box12112_25_gram371_run0 := by decide +kernel

private theorem box12112_25_gram371_run : box12112_25_gram370_left.bind (run row12112Orientation.signs 22 0x8610619881968063869291729271928691837183816386907283936290628052863281326132603250322130) = box12112_25_gram371_run0 :=
  box12112_25_gram371_run0_eq

def box12112_25_gram371 : Tree 12 := .close 22 0x8610619881968063869291729271928691837183816386907283936290628052863281326132603250322130
private theorem box12112_25_gram371_checked : box12112_25_gram371.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram370_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram371_run (by decide +kernel)

private def box12112_25_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram370_right.bind (run row12112Orientation.signs 5 0x82969286863292712130))).map Grid.toRows)
private def box12112_25_gram372_run0 : Option (Grid 12) := box12112_25_gram372_run0Rows.map Grid.ofRows
private theorem box12112_25_gram372_run0_eq : (box12112_25_gram370_right.bind (run row12112Orientation.signs 5 0x82969286863292712130)) = box12112_25_gram372_run0 := by decide +kernel

private theorem box12112_25_gram372_run : box12112_25_gram370_right.bind (run row12112Orientation.signs 5 0x82969286863292712130) = box12112_25_gram372_run0 :=
  box12112_25_gram372_run0_eq

def box12112_25_gram372 : Tree 12 := .close 5 0x82969286863292712130
private theorem box12112_25_gram372_checked : box12112_25_gram372.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram370_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram372_run (by decide +kernel)

def box12112_25_gram370 : Tree 12 := .split 3 0x907171838152 2 3 (71448222525592) box12112_25_gram371 box12112_25_gram372
private theorem box12112_25_gram370_checked : box12112_25_gram370.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram368_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram370_run box12112_25_gram370_left_eq box12112_25_gram370_right_eq box12112_25_gram371_checked box12112_25_gram372_checked

def box12112_25_gram368 : Tree 12 := .split 8 0x70639271768391839362906286326032 2 8 (-129203739988457) box12112_25_gram369 box12112_25_gram370
private theorem box12112_25_gram368_checked : box12112_25_gram368.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram367_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram368_run box12112_25_gram368_left_eq box12112_25_gram368_right_eq box12112_25_gram369_checked box12112_25_gram370_checked

private def box12112_25_gram373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram367_right.bind (run row12112Orientation.signs 14 0x86909071918370639362927176839183867393629062763261326032))).map Grid.toRows)
private def box12112_25_gram373_run0 : Option (Grid 12) := box12112_25_gram373_run0Rows.map Grid.ofRows
private theorem box12112_25_gram373_run0_eq : (box12112_25_gram367_right.bind (run row12112Orientation.signs 14 0x86909071918370639362927176839183867393629062763261326032)) = box12112_25_gram373_run0 := by decide +kernel

private theorem box12112_25_gram373_run : box12112_25_gram367_right.bind (run row12112Orientation.signs 14 0x86909071918370639362927176839183867393629062763261326032) = box12112_25_gram373_run0 :=
  box12112_25_gram373_run0_eq

private def box12112_25_gram373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram373_run0 0 0 2 8 (-129203739988457) false).map Grid.toRows)
private def box12112_25_gram373_left : Option (Grid 12) := box12112_25_gram373_leftRows.map Grid.ofRows
private theorem box12112_25_gram373_left_eq : splitChild? row12112Orientation.signs box12112_25_gram373_run0 0 0 2 8 (-129203739988457) false = box12112_25_gram373_left := by decide +kernel

private def box12112_25_gram373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram373_run0 0 0 2 8 (-129203739988457) true).map Grid.toRows)
private def box12112_25_gram373_right : Option (Grid 12) := box12112_25_gram373_rightRows.map Grid.ofRows
private theorem box12112_25_gram373_right_eq : splitChild? row12112Orientation.signs box12112_25_gram373_run0 0 0 2 8 (-129203739988457) true = box12112_25_gram373_right := by decide +kernel

private def box12112_25_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram373_left.bind (run row12112Orientation.signs 7 0x3198819691839382815286328132))).map Grid.toRows)
private def box12112_25_gram374_run0 : Option (Grid 12) := box12112_25_gram374_run0Rows.map Grid.ofRows
private theorem box12112_25_gram374_run0_eq : (box12112_25_gram373_left.bind (run row12112Orientation.signs 7 0x3198819691839382815286328132)) = box12112_25_gram374_run0 := by decide +kernel

private theorem box12112_25_gram374_run : box12112_25_gram373_left.bind (run row12112Orientation.signs 7 0x3198819691839382815286328132) = box12112_25_gram374_run0 :=
  box12112_25_gram374_run0_eq

def box12112_25_gram374 : Tree 12 := .close 7 0x3198819691839382815286328132
private theorem box12112_25_gram374_checked : box12112_25_gram374.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram373_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram374_run (by decide +kernel)

private theorem box12112_25_gram375_run : box12112_25_gram373_right.bind (run row12112Orientation.signs 0 0x0) = box12112_25_gram373_right :=
  run_from_zero row12112Orientation.signs 0 box12112_25_gram373_right

private def box12112_25_gram375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram373_right 0 0 2 3 (71448222525592) false).map Grid.toRows)
private def box12112_25_gram375_left : Option (Grid 12) := box12112_25_gram375_leftRows.map Grid.ofRows
private theorem box12112_25_gram375_left_eq : splitChild? row12112Orientation.signs box12112_25_gram373_right 0 0 2 3 (71448222525592) false = box12112_25_gram375_left := by decide +kernel

private def box12112_25_gram375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram373_right 0 0 2 3 (71448222525592) true).map Grid.toRows)
private def box12112_25_gram375_right : Option (Grid 12) := box12112_25_gram375_rightRows.map Grid.ofRows
private theorem box12112_25_gram375_right_eq : splitChild? row12112Orientation.signs box12112_25_gram373_right 0 0 2 3 (71448222525592) true = box12112_25_gram375_right := by decide +kernel

private def box12112_25_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram375_left.bind (run row12112Orientation.signs 20 0x61946481869064304031432184914391907142109183718393629062815281326132513260322130))).map Grid.toRows)
private def box12112_25_gram376_run0 : Option (Grid 12) := box12112_25_gram376_run0Rows.map Grid.ofRows
private theorem box12112_25_gram376_run0_eq : (box12112_25_gram375_left.bind (run row12112Orientation.signs 20 0x61946481869064304031432184914391907142109183718393629062815281326132513260322130)) = box12112_25_gram376_run0 := by decide +kernel

private theorem box12112_25_gram376_run : box12112_25_gram375_left.bind (run row12112Orientation.signs 20 0x61946481869064304031432184914391907142109183718393629062815281326132513260322130) = box12112_25_gram376_run0 :=
  box12112_25_gram376_run0_eq

def box12112_25_gram376 : Tree 12 := .close 20 0x61946481869064304031432184914391907142109183718393629062815281326132513260322130
private theorem box12112_25_gram376_checked : box12112_25_gram376.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram375_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram376_run (by decide +kernel)

private def box12112_25_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram375_right.bind (run row12112Orientation.signs 12 0x819681939183869293629271928672838632813261322130))).map Grid.toRows)
private def box12112_25_gram377_run0 : Option (Grid 12) := box12112_25_gram377_run0Rows.map Grid.ofRows
private theorem box12112_25_gram377_run0_eq : (box12112_25_gram375_right.bind (run row12112Orientation.signs 12 0x819681939183869293629271928672838632813261322130)) = box12112_25_gram377_run0 := by decide +kernel

private theorem box12112_25_gram377_run : box12112_25_gram375_right.bind (run row12112Orientation.signs 12 0x819681939183869293629271928672838632813261322130) = box12112_25_gram377_run0 :=
  box12112_25_gram377_run0_eq

def box12112_25_gram377 : Tree 12 := .close 12 0x819681939183869293629271928672838632813261322130
private theorem box12112_25_gram377_checked : box12112_25_gram377.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram375_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram377_run (by decide +kernel)

def box12112_25_gram375 : Tree 12 := .split 0 0x0 2 3 (71448222525592) box12112_25_gram376 box12112_25_gram377
private theorem box12112_25_gram375_checked : box12112_25_gram375.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram373_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram375_run box12112_25_gram375_left_eq box12112_25_gram375_right_eq box12112_25_gram376_checked box12112_25_gram377_checked

def box12112_25_gram373 : Tree 12 := .split 14 0x86909071918370639362927176839183867393629062763261326032 2 8 (-129203739988457) box12112_25_gram374 box12112_25_gram375
private theorem box12112_25_gram373_checked : box12112_25_gram373.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram367_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram373_run box12112_25_gram373_left_eq box12112_25_gram373_right_eq box12112_25_gram374_checked box12112_25_gram375_checked

def box12112_25_gram367 : Tree 12 := .split 12 0x728592717521728575217283726342538632813251322130 3 6 (7877775931097) box12112_25_gram368 box12112_25_gram373
private theorem box12112_25_gram367_checked : box12112_25_gram367.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram351_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram367_run box12112_25_gram367_left_eq box12112_25_gram367_right_eq box12112_25_gram368_checked box12112_25_gram373_checked

def box12112_25_gram351 : Tree 12 := .split 0 0x0 2 3 (65117759929233) box12112_25_gram352 box12112_25_gram367
private theorem box12112_25_gram351_checked : box12112_25_gram351.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram347_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram351_run box12112_25_gram351_left_eq box12112_25_gram351_right_eq box12112_25_gram352_checked box12112_25_gram367_checked

def box12112_25_gram347 : Tree 12 := .split 7 0x5132867350635162653261326032 2 8 (-140544712837055) box12112_25_gram348 box12112_25_gram351
private theorem box12112_25_gram347_checked : box12112_25_gram347.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram329_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram347_run box12112_25_gram347_left_eq box12112_25_gram347_right_eq box12112_25_gram348_checked box12112_25_gram351_checked

def box12112_25_gram329 : Tree 12 := .split 2 0x72832130 3 6 (-3928857833464) box12112_25_gram330 box12112_25_gram347
theorem box12112_25_gram329_checked : box12112_25_gram329.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram221_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram329_run box12112_25_gram329_left_eq box12112_25_gram329_right_eq box12112_25_gram330_checked box12112_25_gram347_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
