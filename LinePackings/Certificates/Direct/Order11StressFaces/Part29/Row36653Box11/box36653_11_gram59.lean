module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box11.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box11.Bounds

/-! # Gram checks for row 36653 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_11_gram59_run : box36653_11_gram1_right.bind (run row36653Orientation.signs 0 0x0) = box36653_11_gram1_right :=
  run_from_zero row36653Orientation.signs 0 box36653_11_gram1_right

private def box36653_11_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram1_right 0 0 5 8 (-99565591750783) false).map Grid.toRows)
private def box36653_11_gram59_left : Option (Grid 11) := box36653_11_gram59_leftRows.map Grid.ofRows
private theorem box36653_11_gram59_left_eq : splitChild? row36653Orientation.signs box36653_11_gram1_right 0 0 5 8 (-99565591750783) false = box36653_11_gram59_left := by decide +kernel

private def box36653_11_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram1_right 0 0 5 8 (-99565591750783) true).map Grid.toRows)
private def box36653_11_gram59_right : Option (Grid 11) := box36653_11_gram59_rightRows.map Grid.ofRows
private theorem box36653_11_gram59_right_eq : splitChild? row36653Orientation.signs box36653_11_gram1_right 0 0 5 8 (-99565591750783) true = box36653_11_gram59_right := by decide +kernel

private theorem box36653_11_gram60_run : box36653_11_gram59_left.bind (run row36653Orientation.signs 0 0x0) = box36653_11_gram59_left :=
  run_from_zero row36653Orientation.signs 0 box36653_11_gram59_left

private def box36653_11_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram59_left 0 0 0 5 (49660330265026) false).map Grid.toRows)
private def box36653_11_gram60_left : Option (Grid 11) := box36653_11_gram60_leftRows.map Grid.ofRows
private theorem box36653_11_gram60_left_eq : splitChild? row36653Orientation.signs box36653_11_gram59_left 0 0 0 5 (49660330265026) false = box36653_11_gram60_left := by decide +kernel

private def box36653_11_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram59_left 0 0 0 5 (49660330265026) true).map Grid.toRows)
private def box36653_11_gram60_right : Option (Grid 11) := box36653_11_gram60_rightRows.map Grid.ofRows
private theorem box36653_11_gram60_right_eq : splitChild? row36653Orientation.signs box36653_11_gram59_left 0 0 0 5 (49660330265026) true = box36653_11_gram60_right := by decide +kernel

private def box36653_11_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram60_left.bind (run row36653Orientation.signs 4 0x5021215050212150))).map Grid.toRows)
private def box36653_11_gram61_run0 : Option (Grid 11) := box36653_11_gram61_run0Rows.map Grid.ofRows
private theorem box36653_11_gram61_run0_eq : (box36653_11_gram60_left.bind (run row36653Orientation.signs 4 0x5021215050212150)) = box36653_11_gram61_run0 := by decide +kernel

private theorem box36653_11_gram61_run : box36653_11_gram60_left.bind (run row36653Orientation.signs 4 0x5021215050212150) = box36653_11_gram61_run0 :=
  box36653_11_gram61_run0_eq

private def box36653_11_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram61_run0 0 0 0 8 (149470853236539) false).map Grid.toRows)
private def box36653_11_gram61_left : Option (Grid 11) := box36653_11_gram61_leftRows.map Grid.ofRows
private theorem box36653_11_gram61_left_eq : splitChild? row36653Orientation.signs box36653_11_gram61_run0 0 0 0 8 (149470853236539) false = box36653_11_gram61_left := by decide +kernel

private def box36653_11_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram61_run0 0 0 0 8 (149470853236539) true).map Grid.toRows)
private def box36653_11_gram61_right : Option (Grid 11) := box36653_11_gram61_rightRows.map Grid.ofRows
private theorem box36653_11_gram61_right_eq : splitChild? row36653Orientation.signs box36653_11_gram61_run0 0 0 0 8 (149470853236539) true = box36653_11_gram61_right := by decide +kernel

private def box36653_11_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram61_left.bind (run row36653Orientation.signs 2 0xa0838210))).map Grid.toRows)
private def box36653_11_gram62_run0 : Option (Grid 11) := box36653_11_gram62_run0Rows.map Grid.ofRows
private theorem box36653_11_gram62_run0_eq : (box36653_11_gram61_left.bind (run row36653Orientation.signs 2 0xa0838210)) = box36653_11_gram62_run0 := by decide +kernel

private theorem box36653_11_gram62_run : box36653_11_gram61_left.bind (run row36653Orientation.signs 2 0xa0838210) = box36653_11_gram62_run0 :=
  box36653_11_gram62_run0_eq

private def box36653_11_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram62_run0 0 0 5 8 (-149470853236540) false).map Grid.toRows)
private def box36653_11_gram62_left : Option (Grid 11) := box36653_11_gram62_leftRows.map Grid.ofRows
private theorem box36653_11_gram62_left_eq : splitChild? row36653Orientation.signs box36653_11_gram62_run0 0 0 5 8 (-149470853236540) false = box36653_11_gram62_left := by decide +kernel

private def box36653_11_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram62_run0 0 0 5 8 (-149470853236540) true).map Grid.toRows)
private def box36653_11_gram62_right : Option (Grid 11) := box36653_11_gram62_rightRows.map Grid.ofRows
private theorem box36653_11_gram62_right_eq : splitChild? row36653Orientation.signs box36653_11_gram62_run0 0 0 5 8 (-149470853236540) true = box36653_11_gram62_right := by decide +kernel

private def box36653_11_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram62_left.bind (run row36653Orientation.signs 8 0xa45040a5a054a083a052a3424380421040a5a285a0524051321054a882a5a28531808150))).map Grid.toRows)
private def box36653_11_gram63_run0 : Option (Grid 11) := box36653_11_gram63_run0Rows.map Grid.ofRows
private theorem box36653_11_gram63_run0_eq : (box36653_11_gram62_left.bind (run row36653Orientation.signs 8 0xa45040a5a054a083a052a3424380421040a5a285a0524051321054a882a5a28531808150)) = box36653_11_gram63_run0 := by decide +kernel

private def box36653_11_gram63_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram63_run0.bind (run row36653Orientation.signs 8 0xa45040a5a054a083a052a3424380421040a5a285))).map Grid.toRows)
private def box36653_11_gram63_run8 : Option (Grid 11) := box36653_11_gram63_run8Rows.map Grid.ofRows
private theorem box36653_11_gram63_run8_eq : (box36653_11_gram63_run0.bind (run row36653Orientation.signs 8 0xa45040a5a054a083a052a3424380421040a5a285)) = box36653_11_gram63_run8 := by decide +kernel

private def box36653_11_gram63_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram63_run8.bind (run row36653Orientation.signs 2 0xa45040a5))).map Grid.toRows)
private def box36653_11_gram63_run16 : Option (Grid 11) := box36653_11_gram63_run16Rows.map Grid.ofRows
private theorem box36653_11_gram63_run16_eq : (box36653_11_gram63_run8.bind (run row36653Orientation.signs 2 0xa45040a5)) = box36653_11_gram63_run16 := by decide +kernel

private theorem box36653_11_gram63_run : box36653_11_gram62_left.bind (run row36653Orientation.signs 18 0xa45040a5a054a083a052a3424380421040a5a285a0524051321054a882a5a28531808150) = box36653_11_gram63_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0xa45040a5a054a083a052a3424380421040a5a285a0524051321054a882a5a28531808150 box36653_11_gram63_run0_eq (run_from_eq row36653Orientation.signs 8 2 0xa45040a5a054a083a052a3424380421040a5a285 box36653_11_gram63_run8_eq (box36653_11_gram63_run16_eq))

def box36653_11_gram63 : Tree 11 := .close 18 0xa45040a5a054a083a052a3424380421040a5a285a0524051321054a882a5a28531808150
private theorem box36653_11_gram63_checked : box36653_11_gram63.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram62_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram63_run (by decide +kernel)

private def box36653_11_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram62_right.bind (run row36653Orientation.signs 8 0x8053538080a5a052531053a8a285318082508150))).map Grid.toRows)
private def box36653_11_gram64_run0 : Option (Grid 11) := box36653_11_gram64_run0Rows.map Grid.ofRows
private theorem box36653_11_gram64_run0_eq : (box36653_11_gram62_right.bind (run row36653Orientation.signs 8 0x8053538080a5a052531053a8a285318082508150)) = box36653_11_gram64_run0 := by decide +kernel

private def box36653_11_gram64_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram64_run0.bind (run row36653Orientation.signs 2 0x80535380))).map Grid.toRows)
private def box36653_11_gram64_run8 : Option (Grid 11) := box36653_11_gram64_run8Rows.map Grid.ofRows
private theorem box36653_11_gram64_run8_eq : (box36653_11_gram64_run0.bind (run row36653Orientation.signs 2 0x80535380)) = box36653_11_gram64_run8 := by decide +kernel

private theorem box36653_11_gram64_run : box36653_11_gram62_right.bind (run row36653Orientation.signs 10 0x8053538080a5a052531053a8a285318082508150) = box36653_11_gram64_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x8053538080a5a052531053a8a285318082508150 box36653_11_gram64_run0_eq (box36653_11_gram64_run8_eq)

def box36653_11_gram64 : Tree 11 := .close 10 0x8053538080a5a052531053a8a285318082508150
private theorem box36653_11_gram64_checked : box36653_11_gram64.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram62_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram64_run (by decide +kernel)

def box36653_11_gram62 : Tree 11 := .split 2 0xa0838210 5 8 (-149470853236540) box36653_11_gram63 box36653_11_gram64
private theorem box36653_11_gram62_checked : box36653_11_gram62.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram61_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram62_run box36653_11_gram62_left_eq box36653_11_gram62_right_eq box36653_11_gram63_checked box36653_11_gram64_checked

private def box36653_11_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram61_right.bind (run row36653Orientation.signs 8 0x4380421032104083316061524380536065205310821060834083425150213180815021508130))).map Grid.toRows)
private def box36653_11_gram65_run0 : Option (Grid 11) := box36653_11_gram65_run0Rows.map Grid.ofRows
private theorem box36653_11_gram65_run0_eq : (box36653_11_gram61_right.bind (run row36653Orientation.signs 8 0x4380421032104083316061524380536065205310821060834083425150213180815021508130)) = box36653_11_gram65_run0 := by decide +kernel

private def box36653_11_gram65_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram65_run0.bind (run row36653Orientation.signs 8 0x43804210321040833160615243805360652053108210))).map Grid.toRows)
private def box36653_11_gram65_run8 : Option (Grid 11) := box36653_11_gram65_run8Rows.map Grid.ofRows
private theorem box36653_11_gram65_run8_eq : (box36653_11_gram65_run0.bind (run row36653Orientation.signs 8 0x43804210321040833160615243805360652053108210)) = box36653_11_gram65_run8 := by decide +kernel

private def box36653_11_gram65_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram65_run8.bind (run row36653Orientation.signs 3 0x438042103210))).map Grid.toRows)
private def box36653_11_gram65_run16 : Option (Grid 11) := box36653_11_gram65_run16Rows.map Grid.ofRows
private theorem box36653_11_gram65_run16_eq : (box36653_11_gram65_run8.bind (run row36653Orientation.signs 3 0x438042103210)) = box36653_11_gram65_run16 := by decide +kernel

private theorem box36653_11_gram65_run : box36653_11_gram61_right.bind (run row36653Orientation.signs 19 0x4380421032104083316061524380536065205310821060834083425150213180815021508130) = box36653_11_gram65_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x4380421032104083316061524380536065205310821060834083425150213180815021508130 box36653_11_gram65_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x43804210321040833160615243805360652053108210 box36653_11_gram65_run8_eq (box36653_11_gram65_run16_eq))

private def box36653_11_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram65_run16 0 0 5 8 (-149470853236540) false).map Grid.toRows)
private def box36653_11_gram65_left : Option (Grid 11) := box36653_11_gram65_leftRows.map Grid.ofRows
private theorem box36653_11_gram65_left_eq : splitChild? row36653Orientation.signs box36653_11_gram65_run16 0 0 5 8 (-149470853236540) false = box36653_11_gram65_left := by decide +kernel

private def box36653_11_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram65_run16 0 0 5 8 (-149470853236540) true).map Grid.toRows)
private def box36653_11_gram65_right : Option (Grid 11) := box36653_11_gram65_rightRows.map Grid.ofRows
private theorem box36653_11_gram65_right_eq : splitChild? row36653Orientation.signs box36653_11_gram65_run16 0 0 5 8 (-149470853236540) true = box36653_11_gram65_right := by decide +kernel

private def box36653_11_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram65_left.bind (run row36653Orientation.signs 8 0x6350653053a8a34243804210a2544251405154a8a285))).map Grid.toRows)
private def box36653_11_gram66_run0 : Option (Grid 11) := box36653_11_gram66_run0Rows.map Grid.ofRows
private theorem box36653_11_gram66_run0_eq : (box36653_11_gram65_left.bind (run row36653Orientation.signs 8 0x6350653053a8a34243804210a2544251405154a8a285)) = box36653_11_gram66_run0 := by decide +kernel

private def box36653_11_gram66_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram66_run0.bind (run row36653Orientation.signs 3 0x6350653053a8))).map Grid.toRows)
private def box36653_11_gram66_run8 : Option (Grid 11) := box36653_11_gram66_run8Rows.map Grid.ofRows
private theorem box36653_11_gram66_run8_eq : (box36653_11_gram66_run0.bind (run row36653Orientation.signs 3 0x6350653053a8)) = box36653_11_gram66_run8 := by decide +kernel

private theorem box36653_11_gram66_run : box36653_11_gram65_left.bind (run row36653Orientation.signs 11 0x6350653053a8a34243804210a2544251405154a8a285) = box36653_11_gram66_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x6350653053a8a34243804210a2544251405154a8a285 box36653_11_gram66_run0_eq (box36653_11_gram66_run8_eq)

def box36653_11_gram66 : Tree 11 := .close 11 0x6350653053a8a34243804210a2544251405154a8a285
private theorem box36653_11_gram66_checked : box36653_11_gram66.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram65_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram66_run (by decide +kernel)

private def box36653_11_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram65_right.bind (run row36653Orientation.signs 8 0x60a5a0836052a361a63131606350653053a8a685a15261526052a342653053a8a2858250))).map Grid.toRows)
private def box36653_11_gram67_run0 : Option (Grid 11) := box36653_11_gram67_run0Rows.map Grid.ofRows
private theorem box36653_11_gram67_run0_eq : (box36653_11_gram65_right.bind (run row36653Orientation.signs 8 0x60a5a0836052a361a63131606350653053a8a685a15261526052a342653053a8a2858250)) = box36653_11_gram67_run0 := by decide +kernel

private def box36653_11_gram67_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram67_run0.bind (run row36653Orientation.signs 8 0x60a5a0836052a361a63131606350653053a8a685))).map Grid.toRows)
private def box36653_11_gram67_run8 : Option (Grid 11) := box36653_11_gram67_run8Rows.map Grid.ofRows
private theorem box36653_11_gram67_run8_eq : (box36653_11_gram67_run0.bind (run row36653Orientation.signs 8 0x60a5a0836052a361a63131606350653053a8a685)) = box36653_11_gram67_run8 := by decide +kernel

private def box36653_11_gram67_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram67_run8.bind (run row36653Orientation.signs 2 0x60a5a083))).map Grid.toRows)
private def box36653_11_gram67_run16 : Option (Grid 11) := box36653_11_gram67_run16Rows.map Grid.ofRows
private theorem box36653_11_gram67_run16_eq : (box36653_11_gram67_run8.bind (run row36653Orientation.signs 2 0x60a5a083)) = box36653_11_gram67_run16 := by decide +kernel

private theorem box36653_11_gram67_run : box36653_11_gram65_right.bind (run row36653Orientation.signs 18 0x60a5a0836052a361a63131606350653053a8a685a15261526052a342653053a8a2858250) = box36653_11_gram67_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x60a5a0836052a361a63131606350653053a8a685a15261526052a342653053a8a2858250 box36653_11_gram67_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x60a5a0836052a361a63131606350653053a8a685 box36653_11_gram67_run8_eq (box36653_11_gram67_run16_eq))

def box36653_11_gram67 : Tree 11 := .close 18 0x60a5a0836052a361a63131606350653053a8a685a15261526052a342653053a8a2858250
private theorem box36653_11_gram67_checked : box36653_11_gram67.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram65_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram67_run (by decide +kernel)

def box36653_11_gram65 : Tree 11 := .split 19 0x4380421032104083316061524380536065205310821060834083425150213180815021508130 5 8 (-149470853236540) box36653_11_gram66 box36653_11_gram67
private theorem box36653_11_gram65_checked : box36653_11_gram65.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram61_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram65_run box36653_11_gram65_left_eq box36653_11_gram65_right_eq box36653_11_gram66_checked box36653_11_gram67_checked

def box36653_11_gram61 : Tree 11 := .split 4 0x5021215050212150 0 8 (149470853236539) box36653_11_gram62 box36653_11_gram65
private theorem box36653_11_gram61_checked : box36653_11_gram61.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram60_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram61_run box36653_11_gram61_left_eq box36653_11_gram61_right_eq box36653_11_gram62_checked box36653_11_gram65_checked

private def box36653_11_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram60_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_11_gram68_run0 : Option (Grid 11) := box36653_11_gram68_run0Rows.map Grid.ofRows
private theorem box36653_11_gram68_run0_eq : (box36653_11_gram60_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_11_gram68_run0 := by decide +kernel

private theorem box36653_11_gram68_run : box36653_11_gram60_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_11_gram68_run0 :=
  box36653_11_gram68_run0_eq

private def box36653_11_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram68_run0 0 0 0 8 (149470853236539) false).map Grid.toRows)
private def box36653_11_gram68_left : Option (Grid 11) := box36653_11_gram68_leftRows.map Grid.ofRows
private theorem box36653_11_gram68_left_eq : splitChild? row36653Orientation.signs box36653_11_gram68_run0 0 0 0 8 (149470853236539) false = box36653_11_gram68_left := by decide +kernel

private def box36653_11_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram68_run0 0 0 0 8 (149470853236539) true).map Grid.toRows)
private def box36653_11_gram68_right : Option (Grid 11) := box36653_11_gram68_rightRows.map Grid.ofRows
private theorem box36653_11_gram68_right_eq : splitChild? row36653Orientation.signs box36653_11_gram68_run0 0 0 0 8 (149470853236539) true = box36653_11_gram68_right := by decide +kernel

private def box36653_11_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram68_left.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_11_gram69_run0 : Option (Grid 11) := box36653_11_gram69_run0Rows.map Grid.ofRows
private theorem box36653_11_gram69_run0_eq : (box36653_11_gram68_left.bind (run row36653Orientation.signs 1 0xa083)) = box36653_11_gram69_run0 := by decide +kernel

private theorem box36653_11_gram69_run : box36653_11_gram68_left.bind (run row36653Orientation.signs 1 0xa083) = box36653_11_gram69_run0 :=
  box36653_11_gram69_run0_eq

private def box36653_11_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram69_run0 0 0 5 8 (-149470853236540) false).map Grid.toRows)
private def box36653_11_gram69_left : Option (Grid 11) := box36653_11_gram69_leftRows.map Grid.ofRows
private theorem box36653_11_gram69_left_eq : splitChild? row36653Orientation.signs box36653_11_gram69_run0 0 0 5 8 (-149470853236540) false = box36653_11_gram69_left := by decide +kernel

private def box36653_11_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram69_run0 0 0 5 8 (-149470853236540) true).map Grid.toRows)
private def box36653_11_gram69_right : Option (Grid 11) := box36653_11_gram69_rightRows.map Grid.ofRows
private theorem box36653_11_gram69_right_eq : splitChild? row36653Orientation.signs box36653_11_gram69_run0 0 0 5 8 (-149470853236540) true = box36653_11_gram69_right := by decide +kernel

private def box36653_11_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram69_left.bind (run row36653Orientation.signs 3 0xa15454a882a5))).map Grid.toRows)
private def box36653_11_gram70_run0 : Option (Grid 11) := box36653_11_gram70_run0Rows.map Grid.ofRows
private theorem box36653_11_gram70_run0_eq : (box36653_11_gram69_left.bind (run row36653Orientation.signs 3 0xa15454a882a5)) = box36653_11_gram70_run0 := by decide +kernel

private theorem box36653_11_gram70_run : box36653_11_gram69_left.bind (run row36653Orientation.signs 3 0xa15454a882a5) = box36653_11_gram70_run0 :=
  box36653_11_gram70_run0_eq

private def box36653_11_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram70_run0 0 0 0 5 (74612961007904) false).map Grid.toRows)
private def box36653_11_gram70_left : Option (Grid 11) := box36653_11_gram70_leftRows.map Grid.ofRows
private theorem box36653_11_gram70_left_eq : splitChild? row36653Orientation.signs box36653_11_gram70_run0 0 0 0 5 (74612961007904) false = box36653_11_gram70_left := by decide +kernel

private def box36653_11_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram70_run0 0 0 0 5 (74612961007904) true).map Grid.toRows)
private def box36653_11_gram70_right : Option (Grid 11) := box36653_11_gram70_rightRows.map Grid.ofRows
private theorem box36653_11_gram70_right_eq : splitChild? row36653Orientation.signs box36653_11_gram70_run0 0 0 0 5 (74612961007904) true = box36653_11_gram70_right := by decide +kernel

private def box36653_11_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram70_left.bind (run row36653Orientation.signs 6 0xa052a2858210405181502150))).map Grid.toRows)
private def box36653_11_gram71_run0 : Option (Grid 11) := box36653_11_gram71_run0Rows.map Grid.ofRows
private theorem box36653_11_gram71_run0_eq : (box36653_11_gram70_left.bind (run row36653Orientation.signs 6 0xa052a2858210405181502150)) = box36653_11_gram71_run0 := by decide +kernel

private theorem box36653_11_gram71_run : box36653_11_gram70_left.bind (run row36653Orientation.signs 6 0xa052a2858210405181502150) = box36653_11_gram71_run0 :=
  box36653_11_gram71_run0_eq

private def box36653_11_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram71_run0 0 0 0 8 (124518222493661) false).map Grid.toRows)
private def box36653_11_gram71_left : Option (Grid 11) := box36653_11_gram71_leftRows.map Grid.ofRows
private theorem box36653_11_gram71_left_eq : splitChild? row36653Orientation.signs box36653_11_gram71_run0 0 0 0 8 (124518222493661) false = box36653_11_gram71_left := by decide +kernel

private def box36653_11_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram71_run0 0 0 0 8 (124518222493661) true).map Grid.toRows)
private def box36653_11_gram71_right : Option (Grid 11) := box36653_11_gram71_rightRows.map Grid.ofRows
private theorem box36653_11_gram71_right_eq : splitChild? row36653Orientation.signs box36653_11_gram71_run0 0 0 0 8 (124518222493661) true = box36653_11_gram71_right := by decide +kernel

private def box36653_11_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram71_left.bind (run row36653Orientation.signs 8 0x80a550a4a054a083a052a34243804210321040a5a285a08331808210))).map Grid.toRows)
private def box36653_11_gram72_run0 : Option (Grid 11) := box36653_11_gram72_run0Rows.map Grid.ofRows
private theorem box36653_11_gram72_run0_eq : (box36653_11_gram71_left.bind (run row36653Orientation.signs 8 0x80a550a4a054a083a052a34243804210321040a5a285a08331808210)) = box36653_11_gram72_run0 := by decide +kernel

private def box36653_11_gram72_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram72_run0.bind (run row36653Orientation.signs 6 0x80a550a4a054a083a052a342))).map Grid.toRows)
private def box36653_11_gram72_run8 : Option (Grid 11) := box36653_11_gram72_run8Rows.map Grid.ofRows
private theorem box36653_11_gram72_run8_eq : (box36653_11_gram72_run0.bind (run row36653Orientation.signs 6 0x80a550a4a054a083a052a342)) = box36653_11_gram72_run8 := by decide +kernel

private theorem box36653_11_gram72_run : box36653_11_gram71_left.bind (run row36653Orientation.signs 14 0x80a550a4a054a083a052a34243804210321040a5a285a08331808210) = box36653_11_gram72_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x80a550a4a054a083a052a34243804210321040a5a285a08331808210 box36653_11_gram72_run0_eq (box36653_11_gram72_run8_eq)

def box36653_11_gram72 : Tree 11 := .close 14 0x80a550a4a054a083a052a34243804210321040a5a285a08331808210
private theorem box36653_11_gram72_checked : box36653_11_gram72.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram71_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram72_run (by decide +kernel)

private def box36653_11_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram71_right.bind (run row36653Orientation.signs 7 0x4380421032104081318081508210))).map Grid.toRows)
private def box36653_11_gram73_run0 : Option (Grid 11) := box36653_11_gram73_run0Rows.map Grid.ofRows
private theorem box36653_11_gram73_run0_eq : (box36653_11_gram71_right.bind (run row36653Orientation.signs 7 0x4380421032104081318081508210)) = box36653_11_gram73_run0 := by decide +kernel

private theorem box36653_11_gram73_run : box36653_11_gram71_right.bind (run row36653Orientation.signs 7 0x4380421032104081318081508210) = box36653_11_gram73_run0 :=
  box36653_11_gram73_run0_eq

private def box36653_11_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram73_run0 0 0 5 8 (-174423483979418) false).map Grid.toRows)
private def box36653_11_gram73_left : Option (Grid 11) := box36653_11_gram73_leftRows.map Grid.ofRows
private theorem box36653_11_gram73_left_eq : splitChild? row36653Orientation.signs box36653_11_gram73_run0 0 0 5 8 (-174423483979418) false = box36653_11_gram73_left := by decide +kernel

private def box36653_11_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram73_run0 0 0 5 8 (-174423483979418) true).map Grid.toRows)
private def box36653_11_gram73_right : Option (Grid 11) := box36653_11_gram73_rightRows.map Grid.ofRows
private theorem box36653_11_gram73_right_eq : splitChild? row36653Orientation.signs box36653_11_gram73_run0 0 0 5 8 (-174423483979418) true = box36653_11_gram73_right := by decide +kernel

private def box36653_11_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram73_left.bind (run row36653Orientation.signs 7 0xa054a083a36154a8a68561526580))).map Grid.toRows)
private def box36653_11_gram74_run0 : Option (Grid 11) := box36653_11_gram74_run0Rows.map Grid.ofRows
private theorem box36653_11_gram74_run0_eq : (box36653_11_gram73_left.bind (run row36653Orientation.signs 7 0xa054a083a36154a8a68561526580)) = box36653_11_gram74_run0 := by decide +kernel

private theorem box36653_11_gram74_run : box36653_11_gram73_left.bind (run row36653Orientation.signs 7 0xa054a083a36154a8a68561526580) = box36653_11_gram74_run0 :=
  box36653_11_gram74_run0_eq

def box36653_11_gram74 : Tree 11 := .close 7 0xa054a083a36154a8a68561526580
private theorem box36653_11_gram74_checked : box36653_11_gram74.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram73_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram74_run (by decide +kernel)

private def box36653_11_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram73_right.bind (run row36653Orientation.signs 8 0xa083a342421040a5a054a083a052a342a285))).map Grid.toRows)
private def box36653_11_gram75_run0 : Option (Grid 11) := box36653_11_gram75_run0Rows.map Grid.ofRows
private theorem box36653_11_gram75_run0_eq : (box36653_11_gram73_right.bind (run row36653Orientation.signs 8 0xa083a342421040a5a054a083a052a342a285)) = box36653_11_gram75_run0 := by decide +kernel

private def box36653_11_gram75_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram75_run0.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_11_gram75_run8 : Option (Grid 11) := box36653_11_gram75_run8Rows.map Grid.ofRows
private theorem box36653_11_gram75_run8_eq : (box36653_11_gram75_run0.bind (run row36653Orientation.signs 1 0xa083)) = box36653_11_gram75_run8 := by decide +kernel

private theorem box36653_11_gram75_run : box36653_11_gram73_right.bind (run row36653Orientation.signs 9 0xa083a342421040a5a054a083a052a342a285) = box36653_11_gram75_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa083a342421040a5a054a083a052a342a285 box36653_11_gram75_run0_eq (box36653_11_gram75_run8_eq)

def box36653_11_gram75 : Tree 11 := .close 9 0xa083a342421040a5a054a083a052a342a285
private theorem box36653_11_gram75_checked : box36653_11_gram75.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram73_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram75_run (by decide +kernel)

def box36653_11_gram73 : Tree 11 := .split 7 0x4380421032104081318081508210 5 8 (-174423483979418) box36653_11_gram74 box36653_11_gram75
private theorem box36653_11_gram73_checked : box36653_11_gram73.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram71_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram73_run box36653_11_gram73_left_eq box36653_11_gram73_right_eq box36653_11_gram74_checked box36653_11_gram75_checked

def box36653_11_gram71 : Tree 11 := .split 6 0xa052a2858210405181502150 0 8 (124518222493661) box36653_11_gram72 box36653_11_gram73
private theorem box36653_11_gram71_checked : box36653_11_gram71.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram70_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram71_run box36653_11_gram71_left_eq box36653_11_gram71_right_eq box36653_11_gram72_checked box36653_11_gram73_checked

private def box36653_11_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram70_right.bind (run row36653Orientation.signs 5 0x32605310318081502150))).map Grid.toRows)
private def box36653_11_gram76_run0 : Option (Grid 11) := box36653_11_gram76_run0Rows.map Grid.ofRows
private theorem box36653_11_gram76_run0_eq : (box36653_11_gram70_right.bind (run row36653Orientation.signs 5 0x32605310318081502150)) = box36653_11_gram76_run0 := by decide +kernel

private theorem box36653_11_gram76_run : box36653_11_gram70_right.bind (run row36653Orientation.signs 5 0x32605310318081502150) = box36653_11_gram76_run0 :=
  box36653_11_gram76_run0_eq

private def box36653_11_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram76_run0 0 0 0 8 (124518222493661) false).map Grid.toRows)
private def box36653_11_gram76_left : Option (Grid 11) := box36653_11_gram76_leftRows.map Grid.ofRows
private theorem box36653_11_gram76_left_eq : splitChild? row36653Orientation.signs box36653_11_gram76_run0 0 0 0 8 (124518222493661) false = box36653_11_gram76_left := by decide +kernel

private def box36653_11_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram76_run0 0 0 0 8 (124518222493661) true).map Grid.toRows)
private def box36653_11_gram76_right : Option (Grid 11) := box36653_11_gram76_rightRows.map Grid.ofRows
private theorem box36653_11_gram76_right_eq : splitChild? row36653Orientation.signs box36653_11_gram76_run0 0 0 0 8 (124518222493661) true = box36653_11_gram76_right := by decide +kernel

private def box36653_11_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram76_left.bind (run row36653Orientation.signs 8 0xa054a0528210a285a083318081508210))).map Grid.toRows)
private def box36653_11_gram77_run0 : Option (Grid 11) := box36653_11_gram77_run0Rows.map Grid.ofRows
private theorem box36653_11_gram77_run0_eq : (box36653_11_gram76_left.bind (run row36653Orientation.signs 8 0xa054a0528210a285a083318081508210)) = box36653_11_gram77_run0 := by decide +kernel

private theorem box36653_11_gram77_run : box36653_11_gram76_left.bind (run row36653Orientation.signs 8 0xa054a0528210a285a083318081508210) = box36653_11_gram77_run0 :=
  box36653_11_gram77_run0_eq

private def box36653_11_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram77_run0 0 0 5 8 (-174423483979418) false).map Grid.toRows)
private def box36653_11_gram77_left : Option (Grid 11) := box36653_11_gram77_leftRows.map Grid.ofRows
private theorem box36653_11_gram77_left_eq : splitChild? row36653Orientation.signs box36653_11_gram77_run0 0 0 5 8 (-174423483979418) false = box36653_11_gram77_left := by decide +kernel

private def box36653_11_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram77_run0 0 0 5 8 (-174423483979418) true).map Grid.toRows)
private def box36653_11_gram77_right : Option (Grid 11) := box36653_11_gram77_rightRows.map Grid.ofRows
private theorem box36653_11_gram77_right_eq : splitChild? row36653Orientation.signs box36653_11_gram77_run0 0 0 5 8 (-174423483979418) true = box36653_11_gram77_right := by decide +kernel

private def box36653_11_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram77_left.bind (run row36653Orientation.signs 7 0xa083a360a685a054605265a854a8))).map Grid.toRows)
private def box36653_11_gram78_run0 : Option (Grid 11) := box36653_11_gram78_run0Rows.map Grid.ofRows
private theorem box36653_11_gram78_run0_eq : (box36653_11_gram77_left.bind (run row36653Orientation.signs 7 0xa083a360a685a054605265a854a8)) = box36653_11_gram78_run0 := by decide +kernel

private theorem box36653_11_gram78_run : box36653_11_gram77_left.bind (run row36653Orientation.signs 7 0xa083a360a685a054605265a854a8) = box36653_11_gram78_run0 :=
  box36653_11_gram78_run0_eq

def box36653_11_gram78 : Tree 11 := .close 7 0xa083a360a685a054605265a854a8
private theorem box36653_11_gram78_checked : box36653_11_gram78.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram77_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram78_run (by decide +kernel)

private def box36653_11_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram77_right.bind (run row36653Orientation.signs 8 0xa083a3213180a25081502150a12050a8a083a321a120a285a085))).map Grid.toRows)
private def box36653_11_gram79_run0 : Option (Grid 11) := box36653_11_gram79_run0Rows.map Grid.ofRows
private theorem box36653_11_gram79_run0_eq : (box36653_11_gram77_right.bind (run row36653Orientation.signs 8 0xa083a3213180a25081502150a12050a8a083a321a120a285a085)) = box36653_11_gram79_run0 := by decide +kernel

private def box36653_11_gram79_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram79_run0.bind (run row36653Orientation.signs 5 0xa083a3213180a2508150))).map Grid.toRows)
private def box36653_11_gram79_run8 : Option (Grid 11) := box36653_11_gram79_run8Rows.map Grid.ofRows
private theorem box36653_11_gram79_run8_eq : (box36653_11_gram79_run0.bind (run row36653Orientation.signs 5 0xa083a3213180a2508150)) = box36653_11_gram79_run8 := by decide +kernel

private theorem box36653_11_gram79_run : box36653_11_gram77_right.bind (run row36653Orientation.signs 13 0xa083a3213180a25081502150a12050a8a083a321a120a285a085) = box36653_11_gram79_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0xa083a3213180a25081502150a12050a8a083a321a120a285a085 box36653_11_gram79_run0_eq (box36653_11_gram79_run8_eq)

def box36653_11_gram79 : Tree 11 := .close 13 0xa083a3213180a25081502150a12050a8a083a321a120a285a085
private theorem box36653_11_gram79_checked : box36653_11_gram79.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram77_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram79_run (by decide +kernel)

def box36653_11_gram77 : Tree 11 := .split 8 0xa054a0528210a285a083318081508210 5 8 (-174423483979418) box36653_11_gram78 box36653_11_gram79
private theorem box36653_11_gram77_checked : box36653_11_gram77.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram76_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram77_run box36653_11_gram77_left_eq box36653_11_gram77_right_eq box36653_11_gram78_checked box36653_11_gram79_checked

private def box36653_11_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram76_right.bind (run row36653Orientation.signs 5 0xa0524286a28565808210))).map Grid.toRows)
private def box36653_11_gram80_run0 : Option (Grid 11) := box36653_11_gram80_run0Rows.map Grid.ofRows
private theorem box36653_11_gram80_run0_eq : (box36653_11_gram76_right.bind (run row36653Orientation.signs 5 0xa0524286a28565808210)) = box36653_11_gram80_run0 := by decide +kernel

private theorem box36653_11_gram80_run : box36653_11_gram76_right.bind (run row36653Orientation.signs 5 0xa0524286a28565808210) = box36653_11_gram80_run0 :=
  box36653_11_gram80_run0_eq

private def box36653_11_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram80_run0 0 0 5 8 (-174423483979418) false).map Grid.toRows)
private def box36653_11_gram80_left : Option (Grid 11) := box36653_11_gram80_leftRows.map Grid.ofRows
private theorem box36653_11_gram80_left_eq : splitChild? row36653Orientation.signs box36653_11_gram80_run0 0 0 5 8 (-174423483979418) false = box36653_11_gram80_left := by decide +kernel

private def box36653_11_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram80_run0 0 0 5 8 (-174423483979418) true).map Grid.toRows)
private def box36653_11_gram80_right : Option (Grid 11) := box36653_11_gram80_rightRows.map Grid.ofRows
private theorem box36653_11_gram80_right_eq : splitChild? row36653Orientation.signs box36653_11_gram80_run0 0 0 5 8 (-174423483979418) true = box36653_11_gram80_right := by decide +kernel

private def box36653_11_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram80_left.bind (run row36653Orientation.signs 7 0xa054a083a36054a8a68560526580))).map Grid.toRows)
private def box36653_11_gram81_run0 : Option (Grid 11) := box36653_11_gram81_run0Rows.map Grid.ofRows
private theorem box36653_11_gram81_run0_eq : (box36653_11_gram80_left.bind (run row36653Orientation.signs 7 0xa054a083a36054a8a68560526580)) = box36653_11_gram81_run0 := by decide +kernel

private theorem box36653_11_gram81_run : box36653_11_gram80_left.bind (run row36653Orientation.signs 7 0xa054a083a36054a8a68560526580) = box36653_11_gram81_run0 :=
  box36653_11_gram81_run0_eq

def box36653_11_gram81 : Tree 11 := .close 7 0xa054a083a36054a8a68560526580
private theorem box36653_11_gram81_checked : box36653_11_gram81.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram80_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram81_run (by decide +kernel)

private def box36653_11_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram80_right.bind (run row36653Orientation.signs 8 0x6350653053a8a3424380421040a5a083a3425360428664a260524380421064a8a685a2854085))).map Grid.toRows)
private def box36653_11_gram82_run0 : Option (Grid 11) := box36653_11_gram82_run0Rows.map Grid.ofRows
private theorem box36653_11_gram82_run0_eq : (box36653_11_gram80_right.bind (run row36653Orientation.signs 8 0x6350653053a8a3424380421040a5a083a3425360428664a260524380421064a8a685a2854085)) = box36653_11_gram82_run0 := by decide +kernel

private def box36653_11_gram82_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram82_run0.bind (run row36653Orientation.signs 8 0x6350653053a8a3424380421040a5a083a34253604286))).map Grid.toRows)
private def box36653_11_gram82_run8 : Option (Grid 11) := box36653_11_gram82_run8Rows.map Grid.ofRows
private theorem box36653_11_gram82_run8_eq : (box36653_11_gram82_run0.bind (run row36653Orientation.signs 8 0x6350653053a8a3424380421040a5a083a34253604286)) = box36653_11_gram82_run8 := by decide +kernel

private def box36653_11_gram82_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram82_run8.bind (run row36653Orientation.signs 3 0x6350653053a8))).map Grid.toRows)
private def box36653_11_gram82_run16 : Option (Grid 11) := box36653_11_gram82_run16Rows.map Grid.ofRows
private theorem box36653_11_gram82_run16_eq : (box36653_11_gram82_run8.bind (run row36653Orientation.signs 3 0x6350653053a8)) = box36653_11_gram82_run16 := by decide +kernel

private theorem box36653_11_gram82_run : box36653_11_gram80_right.bind (run row36653Orientation.signs 19 0x6350653053a8a3424380421040a5a083a3425360428664a260524380421064a8a685a2854085) = box36653_11_gram82_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x6350653053a8a3424380421040a5a083a3425360428664a260524380421064a8a685a2854085 box36653_11_gram82_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x6350653053a8a3424380421040a5a083a34253604286 box36653_11_gram82_run8_eq (box36653_11_gram82_run16_eq))

def box36653_11_gram82 : Tree 11 := .close 19 0x6350653053a8a3424380421040a5a083a3425360428664a260524380421064a8a685a2854085
private theorem box36653_11_gram82_checked : box36653_11_gram82.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram80_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram82_run (by decide +kernel)

def box36653_11_gram80 : Tree 11 := .split 5 0xa0524286a28565808210 5 8 (-174423483979418) box36653_11_gram81 box36653_11_gram82
private theorem box36653_11_gram80_checked : box36653_11_gram80.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram76_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram80_run box36653_11_gram80_left_eq box36653_11_gram80_right_eq box36653_11_gram81_checked box36653_11_gram82_checked

def box36653_11_gram76 : Tree 11 := .split 5 0x32605310318081502150 0 8 (124518222493661) box36653_11_gram77 box36653_11_gram80
private theorem box36653_11_gram76_checked : box36653_11_gram76.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram70_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram76_run box36653_11_gram76_left_eq box36653_11_gram76_right_eq box36653_11_gram77_checked box36653_11_gram80_checked

def box36653_11_gram70 : Tree 11 := .split 3 0xa15454a882a5 0 5 (74612961007904) box36653_11_gram71 box36653_11_gram76
private theorem box36653_11_gram70_checked : box36653_11_gram70.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram69_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram70_run box36653_11_gram70_left_eq box36653_11_gram70_right_eq box36653_11_gram71_checked box36653_11_gram76_checked

private theorem box36653_11_gram83_run : box36653_11_gram69_right.bind (run row36653Orientation.signs 0 0x0) = box36653_11_gram69_right :=
  run_from_zero row36653Orientation.signs 0 box36653_11_gram69_right

private def box36653_11_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram69_right 0 0 0 5 (74612961007904) false).map Grid.toRows)
private def box36653_11_gram83_left : Option (Grid 11) := box36653_11_gram83_leftRows.map Grid.ofRows
private theorem box36653_11_gram83_left_eq : splitChild? row36653Orientation.signs box36653_11_gram69_right 0 0 0 5 (74612961007904) false = box36653_11_gram83_left := by decide +kernel

private def box36653_11_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram69_right 0 0 0 5 (74612961007904) true).map Grid.toRows)
private def box36653_11_gram83_right : Option (Grid 11) := box36653_11_gram83_rightRows.map Grid.ofRows
private theorem box36653_11_gram83_right_eq : splitChild? row36653Orientation.signs box36653_11_gram69_right 0 0 0 5 (74612961007904) true = box36653_11_gram83_right := by decide +kernel

private theorem box36653_11_gram84_run : box36653_11_gram83_left.bind (run row36653Orientation.signs 0 0x0) = box36653_11_gram83_left :=
  run_from_zero row36653Orientation.signs 0 box36653_11_gram83_left

private def box36653_11_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram83_left 0 0 5 8 (-124518222493662) false).map Grid.toRows)
private def box36653_11_gram84_left : Option (Grid 11) := box36653_11_gram84_leftRows.map Grid.ofRows
private theorem box36653_11_gram84_left_eq : splitChild? row36653Orientation.signs box36653_11_gram83_left 0 0 5 8 (-124518222493662) false = box36653_11_gram84_left := by decide +kernel

private def box36653_11_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram83_left 0 0 5 8 (-124518222493662) true).map Grid.toRows)
private def box36653_11_gram84_right : Option (Grid 11) := box36653_11_gram84_rightRows.map Grid.ofRows
private theorem box36653_11_gram84_right_eq : splitChild? row36653Orientation.signs box36653_11_gram83_left 0 0 5 8 (-124518222493662) true = box36653_11_gram84_right := by decide +kernel

private def box36653_11_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram84_left.bind (run row36653Orientation.signs 8 0x508380535380531050a880a5a085a0833180815080a5a085a05253a8a2858250))).map Grid.toRows)
private def box36653_11_gram85_run0 : Option (Grid 11) := box36653_11_gram85_run0Rows.map Grid.ofRows
private theorem box36653_11_gram85_run0_eq : (box36653_11_gram84_left.bind (run row36653Orientation.signs 8 0x508380535380531050a880a5a085a0833180815080a5a085a05253a8a2858250)) = box36653_11_gram85_run0 := by decide +kernel

private def box36653_11_gram85_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram85_run0.bind (run row36653Orientation.signs 8 0x508380535380531050a880a5a085a083))).map Grid.toRows)
private def box36653_11_gram85_run8 : Option (Grid 11) := box36653_11_gram85_run8Rows.map Grid.ofRows
private theorem box36653_11_gram85_run8_eq : (box36653_11_gram85_run0.bind (run row36653Orientation.signs 8 0x508380535380531050a880a5a085a083)) = box36653_11_gram85_run8 := by decide +kernel

private theorem box36653_11_gram85_run : box36653_11_gram84_left.bind (run row36653Orientation.signs 16 0x508380535380531050a880a5a085a0833180815080a5a085a05253a8a2858250) = box36653_11_gram85_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x508380535380531050a880a5a085a0833180815080a5a085a05253a8a2858250 box36653_11_gram85_run0_eq (box36653_11_gram85_run8_eq)

def box36653_11_gram85 : Tree 11 := .close 16 0x508380535380531050a880a5a085a0833180815080a5a085a05253a8a2858250
private theorem box36653_11_gram85_checked : box36653_11_gram85.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram84_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram85_run (by decide +kernel)

private def box36653_11_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram84_right.bind (run row36653Orientation.signs 7 0xa85050a880a5a085a052a2858250))).map Grid.toRows)
private def box36653_11_gram86_run0 : Option (Grid 11) := box36653_11_gram86_run0Rows.map Grid.ofRows
private theorem box36653_11_gram86_run0_eq : (box36653_11_gram84_right.bind (run row36653Orientation.signs 7 0xa85050a880a5a085a052a2858250)) = box36653_11_gram86_run0 := by decide +kernel

private theorem box36653_11_gram86_run : box36653_11_gram84_right.bind (run row36653Orientation.signs 7 0xa85050a880a5a085a052a2858250) = box36653_11_gram86_run0 :=
  box36653_11_gram86_run0_eq

def box36653_11_gram86 : Tree 11 := .close 7 0xa85050a880a5a085a052a2858250
private theorem box36653_11_gram86_checked : box36653_11_gram86.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram84_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram86_run (by decide +kernel)

def box36653_11_gram84 : Tree 11 := .split 0 0x0 5 8 (-124518222493662) box36653_11_gram85 box36653_11_gram86
private theorem box36653_11_gram84_checked : box36653_11_gram84.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram83_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram84_run box36653_11_gram84_left_eq box36653_11_gram84_right_eq box36653_11_gram85_checked box36653_11_gram86_checked

private def box36653_11_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram83_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_11_gram87_run0 : Option (Grid 11) := box36653_11_gram87_run0Rows.map Grid.ofRows
private theorem box36653_11_gram87_run0_eq : (box36653_11_gram83_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_11_gram87_run0 := by decide +kernel

private theorem box36653_11_gram87_run : box36653_11_gram83_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_11_gram87_run0 :=
  box36653_11_gram87_run0_eq

private def box36653_11_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram87_run0 0 0 5 8 (-124518222493662) false).map Grid.toRows)
private def box36653_11_gram87_left : Option (Grid 11) := box36653_11_gram87_leftRows.map Grid.ofRows
private theorem box36653_11_gram87_left_eq : splitChild? row36653Orientation.signs box36653_11_gram87_run0 0 0 5 8 (-124518222493662) false = box36653_11_gram87_left := by decide +kernel

private def box36653_11_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram87_run0 0 0 5 8 (-124518222493662) true).map Grid.toRows)
private def box36653_11_gram87_right : Option (Grid 11) := box36653_11_gram87_rightRows.map Grid.ofRows
private theorem box36653_11_gram87_right_eq : splitChild? row36653Orientation.signs box36653_11_gram87_run0 0 0 5 8 (-124518222493662) true = box36653_11_gram87_right := by decide +kernel

private def box36653_11_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram87_left.bind (run row36653Orientation.signs 3 0xa052a2858210))).map Grid.toRows)
private def box36653_11_gram88_run0 : Option (Grid 11) := box36653_11_gram88_run0Rows.map Grid.ofRows
private theorem box36653_11_gram88_run0_eq : (box36653_11_gram87_left.bind (run row36653Orientation.signs 3 0xa052a2858210)) = box36653_11_gram88_run0 := by decide +kernel

private theorem box36653_11_gram88_run : box36653_11_gram87_left.bind (run row36653Orientation.signs 3 0xa052a2858210) = box36653_11_gram88_run0 :=
  box36653_11_gram88_run0_eq

private def box36653_11_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram88_run0 0 0 0 8 (124518222493661) false).map Grid.toRows)
private def box36653_11_gram88_left : Option (Grid 11) := box36653_11_gram88_leftRows.map Grid.ofRows
private theorem box36653_11_gram88_left_eq : splitChild? row36653Orientation.signs box36653_11_gram88_run0 0 0 0 8 (124518222493661) false = box36653_11_gram88_left := by decide +kernel

private def box36653_11_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram88_run0 0 0 0 8 (124518222493661) true).map Grid.toRows)
private def box36653_11_gram88_right : Option (Grid 11) := box36653_11_gram88_rightRows.map Grid.ofRows
private theorem box36653_11_gram88_right_eq : splitChild? row36653Orientation.signs box36653_11_gram88_run0 0 0 0 8 (124518222493661) true = box36653_11_gram88_right := by decide +kernel

private def box36653_11_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram88_left.bind (run row36653Orientation.signs 8 0xa083a321a18031808150215050a8a085a083))).map Grid.toRows)
private def box36653_11_gram89_run0 : Option (Grid 11) := box36653_11_gram89_run0Rows.map Grid.ofRows
private theorem box36653_11_gram89_run0_eq : (box36653_11_gram88_left.bind (run row36653Orientation.signs 8 0xa083a321a18031808150215050a8a085a083)) = box36653_11_gram89_run0 := by decide +kernel

private def box36653_11_gram89_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram89_run0.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_11_gram89_run8 : Option (Grid 11) := box36653_11_gram89_run8Rows.map Grid.ofRows
private theorem box36653_11_gram89_run8_eq : (box36653_11_gram89_run0.bind (run row36653Orientation.signs 1 0xa083)) = box36653_11_gram89_run8 := by decide +kernel

private theorem box36653_11_gram89_run : box36653_11_gram88_left.bind (run row36653Orientation.signs 9 0xa083a321a18031808150215050a8a085a083) = box36653_11_gram89_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa083a321a18031808150215050a8a085a083 box36653_11_gram89_run0_eq (box36653_11_gram89_run8_eq)

def box36653_11_gram89 : Tree 11 := .close 9 0xa083a321a18031808150215050a8a085a083
private theorem box36653_11_gram89_checked : box36653_11_gram89.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram88_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram89_run (by decide +kernel)

private def box36653_11_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram88_right.bind (run row36653Orientation.signs 6 0xa28582106582318081508210))).map Grid.toRows)
private def box36653_11_gram90_run0 : Option (Grid 11) := box36653_11_gram90_run0Rows.map Grid.ofRows
private theorem box36653_11_gram90_run0_eq : (box36653_11_gram88_right.bind (run row36653Orientation.signs 6 0xa28582106582318081508210)) = box36653_11_gram90_run0 := by decide +kernel

private theorem box36653_11_gram90_run : box36653_11_gram88_right.bind (run row36653Orientation.signs 6 0xa28582106582318081508210) = box36653_11_gram90_run0 :=
  box36653_11_gram90_run0_eq

private def box36653_11_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram90_run0 0 0 0 5 (87089276379343) false).map Grid.toRows)
private def box36653_11_gram90_left : Option (Grid 11) := box36653_11_gram90_leftRows.map Grid.ofRows
private theorem box36653_11_gram90_left_eq : splitChild? row36653Orientation.signs box36653_11_gram90_run0 0 0 0 5 (87089276379343) false = box36653_11_gram90_left := by decide +kernel

private def box36653_11_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram90_run0 0 0 0 5 (87089276379343) true).map Grid.toRows)
private def box36653_11_gram90_right : Option (Grid 11) := box36653_11_gram90_rightRows.map Grid.ofRows
private theorem box36653_11_gram90_right_eq : splitChild? row36653Orientation.signs box36653_11_gram90_run0 0 0 0 5 (87089276379343) true = box36653_11_gram90_right := by decide +kernel

private def box36653_11_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram90_left.bind (run row36653Orientation.signs 6 0xa083a350a085a05253805310))).map Grid.toRows)
private def box36653_11_gram91_run0 : Option (Grid 11) := box36653_11_gram91_run0Rows.map Grid.ofRows
private theorem box36653_11_gram91_run0_eq : (box36653_11_gram90_left.bind (run row36653Orientation.signs 6 0xa083a350a085a05253805310)) = box36653_11_gram91_run0 := by decide +kernel

private theorem box36653_11_gram91_run : box36653_11_gram90_left.bind (run row36653Orientation.signs 6 0xa083a350a085a05253805310) = box36653_11_gram91_run0 :=
  box36653_11_gram91_run0_eq

def box36653_11_gram91 : Tree 11 := .close 6 0xa083a350a085a05253805310
private theorem box36653_11_gram91_checked : box36653_11_gram91.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram90_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram91_run (by decide +kernel)

private def box36653_11_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram90_right.bind (run row36653Orientation.signs 8 0xa085a083a052a3213150a12053a8a285a083a152a32153805360326053108210a2856582a15260523180825081502150))).map Grid.toRows)
private def box36653_11_gram92_run0 : Option (Grid 11) := box36653_11_gram92_run0Rows.map Grid.ofRows
private theorem box36653_11_gram92_run0_eq : (box36653_11_gram90_right.bind (run row36653Orientation.signs 8 0xa085a083a052a3213150a12053a8a285a083a152a32153805360326053108210a2856582a15260523180825081502150)) = box36653_11_gram92_run0 := by decide +kernel

private def box36653_11_gram92_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram92_run0.bind (run row36653Orientation.signs 8 0xa085a083a052a3213150a12053a8a285a083a152a32153805360326053108210))).map Grid.toRows)
private def box36653_11_gram92_run8 : Option (Grid 11) := box36653_11_gram92_run8Rows.map Grid.ofRows
private theorem box36653_11_gram92_run8_eq : (box36653_11_gram92_run0.bind (run row36653Orientation.signs 8 0xa085a083a052a3213150a12053a8a285a083a152a32153805360326053108210)) = box36653_11_gram92_run8 := by decide +kernel

private def box36653_11_gram92_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram92_run8.bind (run row36653Orientation.signs 8 0xa085a083a052a3213150a12053a8a285))).map Grid.toRows)
private def box36653_11_gram92_run16 : Option (Grid 11) := box36653_11_gram92_run16Rows.map Grid.ofRows
private theorem box36653_11_gram92_run16_eq : (box36653_11_gram92_run8.bind (run row36653Orientation.signs 8 0xa085a083a052a3213150a12053a8a285)) = box36653_11_gram92_run16 := by decide +kernel

private theorem box36653_11_gram92_run : box36653_11_gram90_right.bind (run row36653Orientation.signs 24 0xa085a083a052a3213150a12053a8a285a083a152a32153805360326053108210a2856582a15260523180825081502150) = box36653_11_gram92_run16 :=
  run_from_eq row36653Orientation.signs 8 16 0xa085a083a052a3213150a12053a8a285a083a152a32153805360326053108210a2856582a15260523180825081502150 box36653_11_gram92_run0_eq (run_from_eq row36653Orientation.signs 8 8 0xa085a083a052a3213150a12053a8a285a083a152a32153805360326053108210 box36653_11_gram92_run8_eq (box36653_11_gram92_run16_eq))

def box36653_11_gram92 : Tree 11 := .close 24 0xa085a083a052a3213150a12053a8a285a083a152a32153805360326053108210a2856582a15260523180825081502150
private theorem box36653_11_gram92_checked : box36653_11_gram92.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram90_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram92_run (by decide +kernel)

def box36653_11_gram90 : Tree 11 := .split 6 0xa28582106582318081508210 0 5 (87089276379343) box36653_11_gram91 box36653_11_gram92
private theorem box36653_11_gram90_checked : box36653_11_gram90.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram88_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram90_run box36653_11_gram90_left_eq box36653_11_gram90_right_eq box36653_11_gram91_checked box36653_11_gram92_checked

def box36653_11_gram88 : Tree 11 := .split 3 0xa052a2858210 0 8 (124518222493661) box36653_11_gram89 box36653_11_gram90
private theorem box36653_11_gram88_checked : box36653_11_gram88.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram87_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram88_run box36653_11_gram88_left_eq box36653_11_gram88_right_eq box36653_11_gram89_checked box36653_11_gram90_checked

private def box36653_11_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram87_right.bind (run row36653Orientation.signs 4 0xa052a285821053a8))).map Grid.toRows)
private def box36653_11_gram93_run0 : Option (Grid 11) := box36653_11_gram93_run0Rows.map Grid.ofRows
private theorem box36653_11_gram93_run0_eq : (box36653_11_gram87_right.bind (run row36653Orientation.signs 4 0xa052a285821053a8)) = box36653_11_gram93_run0 := by decide +kernel

private theorem box36653_11_gram93_run : box36653_11_gram87_right.bind (run row36653Orientation.signs 4 0xa052a285821053a8) = box36653_11_gram93_run0 :=
  box36653_11_gram93_run0_eq

private def box36653_11_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram93_run0 0 0 0 8 (124518222493661) false).map Grid.toRows)
private def box36653_11_gram93_left : Option (Grid 11) := box36653_11_gram93_leftRows.map Grid.ofRows
private theorem box36653_11_gram93_left_eq : splitChild? row36653Orientation.signs box36653_11_gram93_run0 0 0 0 8 (124518222493661) false = box36653_11_gram93_left := by decide +kernel

private def box36653_11_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram93_run0 0 0 0 8 (124518222493661) true).map Grid.toRows)
private def box36653_11_gram93_right : Option (Grid 11) := box36653_11_gram93_rightRows.map Grid.ofRows
private theorem box36653_11_gram93_right_eq : splitChild? row36653Orientation.signs box36653_11_gram93_run0 0 0 0 8 (124518222493661) true = box36653_11_gram93_right := by decide +kernel

private def box36653_11_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram93_left.bind (run row36653Orientation.signs 5 0xa85050a880a5a085a083))).map Grid.toRows)
private def box36653_11_gram94_run0 : Option (Grid 11) := box36653_11_gram94_run0Rows.map Grid.ofRows
private theorem box36653_11_gram94_run0_eq : (box36653_11_gram93_left.bind (run row36653Orientation.signs 5 0xa85050a880a5a085a083)) = box36653_11_gram94_run0 := by decide +kernel

private theorem box36653_11_gram94_run : box36653_11_gram93_left.bind (run row36653Orientation.signs 5 0xa85050a880a5a085a083) = box36653_11_gram94_run0 :=
  box36653_11_gram94_run0_eq

def box36653_11_gram94 : Tree 11 := .close 5 0xa85050a880a5a085a083
private theorem box36653_11_gram94_checked : box36653_11_gram94.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram93_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram94_run (by decide +kernel)

private def box36653_11_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram93_right.bind (run row36653Orientation.signs 8 0x83a0a380a350a0855083a05253805310a285a083318081508210))).map Grid.toRows)
private def box36653_11_gram95_run0 : Option (Grid 11) := box36653_11_gram95_run0Rows.map Grid.ofRows
private theorem box36653_11_gram95_run0_eq : (box36653_11_gram93_right.bind (run row36653Orientation.signs 8 0x83a0a380a350a0855083a05253805310a285a083318081508210)) = box36653_11_gram95_run0 := by decide +kernel

private def box36653_11_gram95_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram95_run0.bind (run row36653Orientation.signs 5 0x83a0a380a350a0855083))).map Grid.toRows)
private def box36653_11_gram95_run8 : Option (Grid 11) := box36653_11_gram95_run8Rows.map Grid.ofRows
private theorem box36653_11_gram95_run8_eq : (box36653_11_gram95_run0.bind (run row36653Orientation.signs 5 0x83a0a380a350a0855083)) = box36653_11_gram95_run8 := by decide +kernel

private theorem box36653_11_gram95_run : box36653_11_gram93_right.bind (run row36653Orientation.signs 13 0x83a0a380a350a0855083a05253805310a285a083318081508210) = box36653_11_gram95_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x83a0a380a350a0855083a05253805310a285a083318081508210 box36653_11_gram95_run0_eq (box36653_11_gram95_run8_eq)

def box36653_11_gram95 : Tree 11 := .close 13 0x83a0a380a350a0855083a05253805310a285a083318081508210
private theorem box36653_11_gram95_checked : box36653_11_gram95.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram93_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram95_run (by decide +kernel)

def box36653_11_gram93 : Tree 11 := .split 4 0xa052a285821053a8 0 8 (124518222493661) box36653_11_gram94 box36653_11_gram95
private theorem box36653_11_gram93_checked : box36653_11_gram93.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram87_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram93_run box36653_11_gram93_left_eq box36653_11_gram93_right_eq box36653_11_gram94_checked box36653_11_gram95_checked

def box36653_11_gram87 : Tree 11 := .split 1 0x2150 5 8 (-124518222493662) box36653_11_gram88 box36653_11_gram93
private theorem box36653_11_gram87_checked : box36653_11_gram87.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram83_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram87_run box36653_11_gram87_left_eq box36653_11_gram87_right_eq box36653_11_gram88_checked box36653_11_gram93_checked

def box36653_11_gram83 : Tree 11 := .split 0 0x0 0 5 (74612961007904) box36653_11_gram84 box36653_11_gram87
private theorem box36653_11_gram83_checked : box36653_11_gram83.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram69_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram83_run box36653_11_gram83_left_eq box36653_11_gram83_right_eq box36653_11_gram84_checked box36653_11_gram87_checked

def box36653_11_gram69 : Tree 11 := .split 1 0xa083 5 8 (-149470853236540) box36653_11_gram70 box36653_11_gram83
private theorem box36653_11_gram69_checked : box36653_11_gram69.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram68_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram69_run box36653_11_gram69_left_eq box36653_11_gram69_right_eq box36653_11_gram70_checked box36653_11_gram83_checked

private def box36653_11_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram68_right.bind (run row36653Orientation.signs 4 0x6083408381308210))).map Grid.toRows)
private def box36653_11_gram96_run0 : Option (Grid 11) := box36653_11_gram96_run0Rows.map Grid.ofRows
private theorem box36653_11_gram96_run0_eq : (box36653_11_gram68_right.bind (run row36653Orientation.signs 4 0x6083408381308210)) = box36653_11_gram96_run0 := by decide +kernel

private theorem box36653_11_gram96_run : box36653_11_gram68_right.bind (run row36653Orientation.signs 4 0x6083408381308210) = box36653_11_gram96_run0 :=
  box36653_11_gram96_run0_eq

private def box36653_11_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram96_run0 0 0 5 8 (-149470853236540) false).map Grid.toRows)
private def box36653_11_gram96_left : Option (Grid 11) := box36653_11_gram96_leftRows.map Grid.ofRows
private theorem box36653_11_gram96_left_eq : splitChild? row36653Orientation.signs box36653_11_gram96_run0 0 0 5 8 (-149470853236540) false = box36653_11_gram96_left := by decide +kernel

private def box36653_11_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram96_run0 0 0 5 8 (-149470853236540) true).map Grid.toRows)
private def box36653_11_gram96_right : Option (Grid 11) := box36653_11_gram96_rightRows.map Grid.ofRows
private theorem box36653_11_gram96_right_eq : splitChild? row36653Orientation.signs box36653_11_gram96_run0 0 0 5 8 (-149470853236540) true = box36653_11_gram96_right := by decide +kernel

private def box36653_11_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram96_left.bind (run row36653Orientation.signs 6 0xa052a285318054a882a581a5))).map Grid.toRows)
private def box36653_11_gram97_run0 : Option (Grid 11) := box36653_11_gram97_run0Rows.map Grid.ofRows
private theorem box36653_11_gram97_run0_eq : (box36653_11_gram96_left.bind (run row36653Orientation.signs 6 0xa052a285318054a882a581a5)) = box36653_11_gram97_run0 := by decide +kernel

private theorem box36653_11_gram97_run : box36653_11_gram96_left.bind (run row36653Orientation.signs 6 0xa052a285318054a882a581a5) = box36653_11_gram97_run0 :=
  box36653_11_gram97_run0_eq

private def box36653_11_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram97_run0 0 0 0 5 (74612961007904) false).map Grid.toRows)
private def box36653_11_gram97_left : Option (Grid 11) := box36653_11_gram97_leftRows.map Grid.ofRows
private theorem box36653_11_gram97_left_eq : splitChild? row36653Orientation.signs box36653_11_gram97_run0 0 0 0 5 (74612961007904) false = box36653_11_gram97_left := by decide +kernel

private def box36653_11_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram97_run0 0 0 0 5 (74612961007904) true).map Grid.toRows)
private def box36653_11_gram97_right : Option (Grid 11) := box36653_11_gram97_rightRows.map Grid.ofRows
private theorem box36653_11_gram97_right_eq : splitChild? row36653Orientation.signs box36653_11_gram97_run0 0 0 0 5 (74612961007904) true = box36653_11_gram97_right := by decide +kernel

private def box36653_11_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram97_left.bind (run row36653Orientation.signs 8 0xa2858210421032104085a054a05221505310))).map Grid.toRows)
private def box36653_11_gram98_run0 : Option (Grid 11) := box36653_11_gram98_run0Rows.map Grid.ofRows
private theorem box36653_11_gram98_run0_eq : (box36653_11_gram97_left.bind (run row36653Orientation.signs 8 0xa2858210421032104085a054a05221505310)) = box36653_11_gram98_run0 := by decide +kernel

private def box36653_11_gram98_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram98_run0.bind (run row36653Orientation.signs 1 0xa285))).map Grid.toRows)
private def box36653_11_gram98_run8 : Option (Grid 11) := box36653_11_gram98_run8Rows.map Grid.ofRows
private theorem box36653_11_gram98_run8_eq : (box36653_11_gram98_run0.bind (run row36653Orientation.signs 1 0xa285)) = box36653_11_gram98_run8 := by decide +kernel

private theorem box36653_11_gram98_run : box36653_11_gram97_left.bind (run row36653Orientation.signs 9 0xa2858210421032104085a054a05221505310) = box36653_11_gram98_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa2858210421032104085a054a05221505310 box36653_11_gram98_run0_eq (box36653_11_gram98_run8_eq)

private def box36653_11_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram98_run8 0 0 0 8 (174423483979417) false).map Grid.toRows)
private def box36653_11_gram98_left : Option (Grid 11) := box36653_11_gram98_leftRows.map Grid.ofRows
private theorem box36653_11_gram98_left_eq : splitChild? row36653Orientation.signs box36653_11_gram98_run8 0 0 0 8 (174423483979417) false = box36653_11_gram98_left := by decide +kernel

private def box36653_11_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram98_run8 0 0 0 8 (174423483979417) true).map Grid.toRows)
private def box36653_11_gram98_right : Option (Grid 11) := box36653_11_gram98_rightRows.map Grid.ofRows
private theorem box36653_11_gram98_right_eq : splitChild? row36653Orientation.signs box36653_11_gram98_run8 0 0 0 8 (174423483979417) true = box36653_11_gram98_right := by decide +kernel

private def box36653_11_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram98_left.bind (run row36653Orientation.signs 8 0x6350653053a8a3425360421040a5a083a3424380))).map Grid.toRows)
private def box36653_11_gram99_run0 : Option (Grid 11) := box36653_11_gram99_run0Rows.map Grid.ofRows
private theorem box36653_11_gram99_run0_eq : (box36653_11_gram98_left.bind (run row36653Orientation.signs 8 0x6350653053a8a3425360421040a5a083a3424380)) = box36653_11_gram99_run0 := by decide +kernel

private def box36653_11_gram99_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram99_run0.bind (run row36653Orientation.signs 2 0x63506530))).map Grid.toRows)
private def box36653_11_gram99_run8 : Option (Grid 11) := box36653_11_gram99_run8Rows.map Grid.ofRows
private theorem box36653_11_gram99_run8_eq : (box36653_11_gram99_run0.bind (run row36653Orientation.signs 2 0x63506530)) = box36653_11_gram99_run8 := by decide +kernel

private theorem box36653_11_gram99_run : box36653_11_gram98_left.bind (run row36653Orientation.signs 10 0x6350653053a8a3425360421040a5a083a3424380) = box36653_11_gram99_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x6350653053a8a3425360421040a5a083a3424380 box36653_11_gram99_run0_eq (box36653_11_gram99_run8_eq)

def box36653_11_gram99 : Tree 11 := .close 10 0x6350653053a8a3425360421040a5a083a3424380
private theorem box36653_11_gram99_checked : box36653_11_gram99.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram98_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram99_run (by decide +kernel)

private def box36653_11_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram98_right.bind (run row36653Orientation.signs 8 0xa153a143a36053603160635043506150653053a860a8a685a1854085a0836152a34243816580318081508130))).map Grid.toRows)
private def box36653_11_gram100_run0 : Option (Grid 11) := box36653_11_gram100_run0Rows.map Grid.ofRows
private theorem box36653_11_gram100_run0_eq : (box36653_11_gram98_right.bind (run row36653Orientation.signs 8 0xa153a143a36053603160635043506150653053a860a8a685a1854085a0836152a34243816580318081508130)) = box36653_11_gram100_run0 := by decide +kernel

private def box36653_11_gram100_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram100_run0.bind (run row36653Orientation.signs 8 0xa153a143a36053603160635043506150653053a860a8a685a1854085))).map Grid.toRows)
private def box36653_11_gram100_run8 : Option (Grid 11) := box36653_11_gram100_run8Rows.map Grid.ofRows
private theorem box36653_11_gram100_run8_eq : (box36653_11_gram100_run0.bind (run row36653Orientation.signs 8 0xa153a143a36053603160635043506150653053a860a8a685a1854085)) = box36653_11_gram100_run8 := by decide +kernel

private def box36653_11_gram100_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram100_run8.bind (run row36653Orientation.signs 6 0xa153a143a360536031606350))).map Grid.toRows)
private def box36653_11_gram100_run16 : Option (Grid 11) := box36653_11_gram100_run16Rows.map Grid.ofRows
private theorem box36653_11_gram100_run16_eq : (box36653_11_gram100_run8.bind (run row36653Orientation.signs 6 0xa153a143a360536031606350)) = box36653_11_gram100_run16 := by decide +kernel

private theorem box36653_11_gram100_run : box36653_11_gram98_right.bind (run row36653Orientation.signs 22 0xa153a143a36053603160635043506150653053a860a8a685a1854085a0836152a34243816580318081508130) = box36653_11_gram100_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0xa153a143a36053603160635043506150653053a860a8a685a1854085a0836152a34243816580318081508130 box36653_11_gram100_run0_eq (run_from_eq row36653Orientation.signs 8 6 0xa153a143a36053603160635043506150653053a860a8a685a1854085 box36653_11_gram100_run8_eq (box36653_11_gram100_run16_eq))

def box36653_11_gram100 : Tree 11 := .close 22 0xa153a143a36053603160635043506150653053a860a8a685a1854085a0836152a34243816580318081508130
private theorem box36653_11_gram100_checked : box36653_11_gram100.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram98_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram100_run (by decide +kernel)

def box36653_11_gram98 : Tree 11 := .split 9 0xa2858210421032104085a054a05221505310 0 8 (174423483979417) box36653_11_gram99 box36653_11_gram100
private theorem box36653_11_gram98_checked : box36653_11_gram98.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram97_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram98_run box36653_11_gram98_left_eq box36653_11_gram98_right_eq box36653_11_gram99_checked box36653_11_gram100_checked

private def box36653_11_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram97_right.bind (run row36653Orientation.signs 8 0x53a8a3424286a285a05443805360326064105410531082104210a68540856152605265802150))).map Grid.toRows)
private def box36653_11_gram101_run0 : Option (Grid 11) := box36653_11_gram101_run0Rows.map Grid.ofRows
private theorem box36653_11_gram101_run0_eq : (box36653_11_gram97_right.bind (run row36653Orientation.signs 8 0x53a8a3424286a285a05443805360326064105410531082104210a68540856152605265802150)) = box36653_11_gram101_run0 := by decide +kernel

private def box36653_11_gram101_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram101_run0.bind (run row36653Orientation.signs 8 0x53a8a3424286a285a054438053603260641054105310))).map Grid.toRows)
private def box36653_11_gram101_run8 : Option (Grid 11) := box36653_11_gram101_run8Rows.map Grid.ofRows
private theorem box36653_11_gram101_run8_eq : (box36653_11_gram101_run0.bind (run row36653Orientation.signs 8 0x53a8a3424286a285a054438053603260641054105310)) = box36653_11_gram101_run8 := by decide +kernel

private def box36653_11_gram101_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram101_run8.bind (run row36653Orientation.signs 3 0x53a8a3424286))).map Grid.toRows)
private def box36653_11_gram101_run16 : Option (Grid 11) := box36653_11_gram101_run16Rows.map Grid.ofRows
private theorem box36653_11_gram101_run16_eq : (box36653_11_gram101_run8.bind (run row36653Orientation.signs 3 0x53a8a3424286)) = box36653_11_gram101_run16 := by decide +kernel

private theorem box36653_11_gram101_run : box36653_11_gram97_right.bind (run row36653Orientation.signs 19 0x53a8a3424286a285a05443805360326064105410531082104210a68540856152605265802150) = box36653_11_gram101_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x53a8a3424286a285a05443805360326064105410531082104210a68540856152605265802150 box36653_11_gram101_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x53a8a3424286a285a054438053603260641054105310 box36653_11_gram101_run8_eq (box36653_11_gram101_run16_eq))

private def box36653_11_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram101_run16 0 0 0 8 (174423483979417) false).map Grid.toRows)
private def box36653_11_gram101_left : Option (Grid 11) := box36653_11_gram101_leftRows.map Grid.ofRows
private theorem box36653_11_gram101_left_eq : splitChild? row36653Orientation.signs box36653_11_gram101_run16 0 0 0 8 (174423483979417) false = box36653_11_gram101_left := by decide +kernel

private def box36653_11_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram101_run16 0 0 0 8 (174423483979417) true).map Grid.toRows)
private def box36653_11_gram101_right : Option (Grid 11) := box36653_11_gram101_rightRows.map Grid.ofRows
private theorem box36653_11_gram101_right_eq : splitChild? row36653Orientation.signs box36653_11_gram101_run16 0 0 0 8 (174423483979417) true = box36653_11_gram101_right := by decide +kernel

private def box36653_11_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram101_left.bind (run row36653Orientation.signs 8 0x30a553a450a4a354a05454a3a08354a0a360536063504350541053a840a5a083a3424380))).map Grid.toRows)
private def box36653_11_gram102_run0 : Option (Grid 11) := box36653_11_gram102_run0Rows.map Grid.ofRows
private theorem box36653_11_gram102_run0_eq : (box36653_11_gram101_left.bind (run row36653Orientation.signs 8 0x30a553a450a4a354a05454a3a08354a0a360536063504350541053a840a5a083a3424380)) = box36653_11_gram102_run0 := by decide +kernel

private def box36653_11_gram102_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram102_run0.bind (run row36653Orientation.signs 8 0x30a553a450a4a354a05454a3a08354a0a3605360))).map Grid.toRows)
private def box36653_11_gram102_run8 : Option (Grid 11) := box36653_11_gram102_run8Rows.map Grid.ofRows
private theorem box36653_11_gram102_run8_eq : (box36653_11_gram102_run0.bind (run row36653Orientation.signs 8 0x30a553a450a4a354a05454a3a08354a0a3605360)) = box36653_11_gram102_run8 := by decide +kernel

private def box36653_11_gram102_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram102_run8.bind (run row36653Orientation.signs 2 0x30a553a4))).map Grid.toRows)
private def box36653_11_gram102_run16 : Option (Grid 11) := box36653_11_gram102_run16Rows.map Grid.ofRows
private theorem box36653_11_gram102_run16_eq : (box36653_11_gram102_run8.bind (run row36653Orientation.signs 2 0x30a553a4)) = box36653_11_gram102_run16 := by decide +kernel

private theorem box36653_11_gram102_run : box36653_11_gram101_left.bind (run row36653Orientation.signs 18 0x30a553a450a4a354a05454a3a08354a0a360536063504350541053a840a5a083a3424380) = box36653_11_gram102_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x30a553a450a4a354a05454a3a08354a0a360536063504350541053a840a5a083a3424380 box36653_11_gram102_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x30a553a450a4a354a05454a3a08354a0a3605360 box36653_11_gram102_run8_eq (box36653_11_gram102_run16_eq))

def box36653_11_gram102 : Tree 11 := .close 18 0x30a553a450a4a354a05454a3a08354a0a360536063504350541053a840a5a083a3424380
private theorem box36653_11_gram102_checked : box36653_11_gram102.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram101_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram102_run (by decide +kernel)

private def box36653_11_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram101_right.bind (run row36653Orientation.signs 8 0x5320321032a83185a26553a4a354a643a3424381658054803180815081308210))).map Grid.toRows)
private def box36653_11_gram103_run0 : Option (Grid 11) := box36653_11_gram103_run0Rows.map Grid.ofRows
private theorem box36653_11_gram103_run0_eq : (box36653_11_gram101_right.bind (run row36653Orientation.signs 8 0x5320321032a83185a26553a4a354a643a3424381658054803180815081308210)) = box36653_11_gram103_run0 := by decide +kernel

private def box36653_11_gram103_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram103_run0.bind (run row36653Orientation.signs 8 0x5320321032a83185a26553a4a354a643))).map Grid.toRows)
private def box36653_11_gram103_run8 : Option (Grid 11) := box36653_11_gram103_run8Rows.map Grid.ofRows
private theorem box36653_11_gram103_run8_eq : (box36653_11_gram103_run0.bind (run row36653Orientation.signs 8 0x5320321032a83185a26553a4a354a643)) = box36653_11_gram103_run8 := by decide +kernel

private theorem box36653_11_gram103_run : box36653_11_gram101_right.bind (run row36653Orientation.signs 16 0x5320321032a83185a26553a4a354a643a3424381658054803180815081308210) = box36653_11_gram103_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x5320321032a83185a26553a4a354a643a3424381658054803180815081308210 box36653_11_gram103_run0_eq (box36653_11_gram103_run8_eq)

def box36653_11_gram103 : Tree 11 := .close 16 0x5320321032a83185a26553a4a354a643a3424381658054803180815081308210
private theorem box36653_11_gram103_checked : box36653_11_gram103.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram101_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram103_run (by decide +kernel)

def box36653_11_gram101 : Tree 11 := .split 19 0x53a8a3424286a285a05443805360326064105410531082104210a68540856152605265802150 0 8 (174423483979417) box36653_11_gram102 box36653_11_gram103
private theorem box36653_11_gram101_checked : box36653_11_gram101.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram97_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram101_run box36653_11_gram101_left_eq box36653_11_gram101_right_eq box36653_11_gram102_checked box36653_11_gram103_checked

def box36653_11_gram97 : Tree 11 := .split 6 0xa052a285318054a882a581a5 0 5 (74612961007904) box36653_11_gram98 box36653_11_gram101
private theorem box36653_11_gram97_checked : box36653_11_gram97.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram96_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram97_run box36653_11_gram97_left_eq box36653_11_gram97_right_eq box36653_11_gram98_checked box36653_11_gram101_checked

private def box36653_11_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram96_right.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_11_gram104_run0 : Option (Grid 11) := box36653_11_gram104_run0Rows.map Grid.ofRows
private theorem box36653_11_gram104_run0_eq : (box36653_11_gram96_right.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_11_gram104_run0 := by decide +kernel

private theorem box36653_11_gram104_run : box36653_11_gram96_right.bind (run row36653Orientation.signs 1 0x53a8) = box36653_11_gram104_run0 :=
  box36653_11_gram104_run0_eq

private def box36653_11_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram104_run0 0 0 0 5 (74612961007904) false).map Grid.toRows)
private def box36653_11_gram104_left : Option (Grid 11) := box36653_11_gram104_leftRows.map Grid.ofRows
private theorem box36653_11_gram104_left_eq : splitChild? row36653Orientation.signs box36653_11_gram104_run0 0 0 0 5 (74612961007904) false = box36653_11_gram104_left := by decide +kernel

private def box36653_11_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram104_run0 0 0 0 5 (74612961007904) true).map Grid.toRows)
private def box36653_11_gram104_right : Option (Grid 11) := box36653_11_gram104_rightRows.map Grid.ofRows
private theorem box36653_11_gram104_right_eq : splitChild? row36653Orientation.signs box36653_11_gram104_run0 0 0 0 5 (74612961007904) true = box36653_11_gram104_right := by decide +kernel

private def box36653_11_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram104_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_11_gram105_run0 : Option (Grid 11) := box36653_11_gram105_run0Rows.map Grid.ofRows
private theorem box36653_11_gram105_run0_eq : (box36653_11_gram104_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_11_gram105_run0 := by decide +kernel

private theorem box36653_11_gram105_run : box36653_11_gram104_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_11_gram105_run0 :=
  box36653_11_gram105_run0_eq

private def box36653_11_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram105_run0 0 0 0 8 (174423483979417) false).map Grid.toRows)
private def box36653_11_gram105_left : Option (Grid 11) := box36653_11_gram105_leftRows.map Grid.ofRows
private theorem box36653_11_gram105_left_eq : splitChild? row36653Orientation.signs box36653_11_gram105_run0 0 0 0 8 (174423483979417) false = box36653_11_gram105_left := by decide +kernel

private def box36653_11_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram105_run0 0 0 0 8 (174423483979417) true).map Grid.toRows)
private def box36653_11_gram105_right : Option (Grid 11) := box36653_11_gram105_rightRows.map Grid.ofRows
private theorem box36653_11_gram105_right_eq : splitChild? row36653Orientation.signs box36653_11_gram105_run0 0 0 0 8 (174423483979417) true = box36653_11_gram105_right := by decide +kernel

private def box36653_11_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram105_left.bind (run row36653Orientation.signs 6 0x421053104083438031808150))).map Grid.toRows)
private def box36653_11_gram106_run0 : Option (Grid 11) := box36653_11_gram106_run0Rows.map Grid.ofRows
private theorem box36653_11_gram106_run0_eq : (box36653_11_gram105_left.bind (run row36653Orientation.signs 6 0x421053104083438031808150)) = box36653_11_gram106_run0 := by decide +kernel

private theorem box36653_11_gram106_run : box36653_11_gram105_left.bind (run row36653Orientation.signs 6 0x421053104083438031808150) = box36653_11_gram106_run0 :=
  box36653_11_gram106_run0_eq

private def box36653_11_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram106_run0 0 0 5 8 (-124518222493662) false).map Grid.toRows)
private def box36653_11_gram106_left : Option (Grid 11) := box36653_11_gram106_leftRows.map Grid.ofRows
private theorem box36653_11_gram106_left_eq : splitChild? row36653Orientation.signs box36653_11_gram106_run0 0 0 5 8 (-124518222493662) false = box36653_11_gram106_left := by decide +kernel

private def box36653_11_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram106_run0 0 0 5 8 (-124518222493662) true).map Grid.toRows)
private def box36653_11_gram106_right : Option (Grid 11) := box36653_11_gram106_rightRows.map Grid.ofRows
private theorem box36653_11_gram106_right_eq : splitChild? row36653Orientation.signs box36653_11_gram106_run0 0 0 5 8 (-124518222493662) true = box36653_11_gram106_right := by decide +kernel

private def box36653_11_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram106_left.bind (run row36653Orientation.signs 8 0x6350653053a860a8a083a052a3423210a685a28565828250))).map Grid.toRows)
private def box36653_11_gram107_run0 : Option (Grid 11) := box36653_11_gram107_run0Rows.map Grid.ofRows
private theorem box36653_11_gram107_run0_eq : (box36653_11_gram106_left.bind (run row36653Orientation.signs 8 0x6350653053a860a8a083a052a3423210a685a28565828250)) = box36653_11_gram107_run0 := by decide +kernel

private def box36653_11_gram107_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram107_run0.bind (run row36653Orientation.signs 4 0x6350653053a860a8))).map Grid.toRows)
private def box36653_11_gram107_run8 : Option (Grid 11) := box36653_11_gram107_run8Rows.map Grid.ofRows
private theorem box36653_11_gram107_run8_eq : (box36653_11_gram107_run0.bind (run row36653Orientation.signs 4 0x6350653053a860a8)) = box36653_11_gram107_run8 := by decide +kernel

private theorem box36653_11_gram107_run : box36653_11_gram106_left.bind (run row36653Orientation.signs 12 0x6350653053a860a8a083a052a3423210a685a28565828250) = box36653_11_gram107_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x6350653053a860a8a083a052a3423210a685a28565828250 box36653_11_gram107_run0_eq (box36653_11_gram107_run8_eq)

def box36653_11_gram107 : Tree 11 := .close 12 0x6350653053a860a8a083a052a3423210a685a28565828250
private theorem box36653_11_gram107_checked : box36653_11_gram107.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram106_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram107_run (by decide +kernel)

private def box36653_11_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram106_right.bind (run row36653Orientation.signs 3 0x53a8a3855380))).map Grid.toRows)
private def box36653_11_gram108_run0 : Option (Grid 11) := box36653_11_gram108_run0Rows.map Grid.ofRows
private theorem box36653_11_gram108_run0_eq : (box36653_11_gram106_right.bind (run row36653Orientation.signs 3 0x53a8a3855380)) = box36653_11_gram108_run0 := by decide +kernel

private theorem box36653_11_gram108_run : box36653_11_gram106_right.bind (run row36653Orientation.signs 3 0x53a8a3855380) = box36653_11_gram108_run0 :=
  box36653_11_gram108_run0_eq

def box36653_11_gram108 : Tree 11 := .close 3 0x53a8a3855380
private theorem box36653_11_gram108_checked : box36653_11_gram108.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram106_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram108_run (by decide +kernel)

def box36653_11_gram106 : Tree 11 := .split 6 0x421053104083438031808150 5 8 (-124518222493662) box36653_11_gram107 box36653_11_gram108
private theorem box36653_11_gram106_checked : box36653_11_gram106.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram105_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram106_run box36653_11_gram106_left_eq box36653_11_gram106_right_eq box36653_11_gram107_checked box36653_11_gram108_checked

private def box36653_11_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram105_right.bind (run row36653Orientation.signs 8 0x6350653053a8a3424380531042103210a285608340834380318081508130))).map Grid.toRows)
private def box36653_11_gram109_run0 : Option (Grid 11) := box36653_11_gram109_run0Rows.map Grid.ofRows
private theorem box36653_11_gram109_run0_eq : (box36653_11_gram105_right.bind (run row36653Orientation.signs 8 0x6350653053a8a3424380531042103210a285608340834380318081508130)) = box36653_11_gram109_run0 := by decide +kernel

private def box36653_11_gram109_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram109_run0.bind (run row36653Orientation.signs 7 0x6350653053a8a342438053104210))).map Grid.toRows)
private def box36653_11_gram109_run8 : Option (Grid 11) := box36653_11_gram109_run8Rows.map Grid.ofRows
private theorem box36653_11_gram109_run8_eq : (box36653_11_gram109_run0.bind (run row36653Orientation.signs 7 0x6350653053a8a342438053104210)) = box36653_11_gram109_run8 := by decide +kernel

private theorem box36653_11_gram109_run : box36653_11_gram105_right.bind (run row36653Orientation.signs 15 0x6350653053a8a3424380531042103210a285608340834380318081508130) = box36653_11_gram109_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x6350653053a8a3424380531042103210a285608340834380318081508130 box36653_11_gram109_run0_eq (box36653_11_gram109_run8_eq)

def box36653_11_gram109 : Tree 11 := .close 15 0x6350653053a8a3424380531042103210a285608340834380318081508130
private theorem box36653_11_gram109_checked : box36653_11_gram109.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram105_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram109_run (by decide +kernel)

def box36653_11_gram105 : Tree 11 := .split 1 0x2150 0 8 (174423483979417) box36653_11_gram106 box36653_11_gram109
private theorem box36653_11_gram105_checked : box36653_11_gram105.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram104_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram105_run box36653_11_gram105_left_eq box36653_11_gram105_right_eq box36653_11_gram106_checked box36653_11_gram109_checked

private def box36653_11_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram104_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_11_gram110_run0 : Option (Grid 11) := box36653_11_gram110_run0Rows.map Grid.ofRows
private theorem box36653_11_gram110_run0_eq : (box36653_11_gram104_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_11_gram110_run0 := by decide +kernel

private theorem box36653_11_gram110_run : box36653_11_gram104_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_11_gram110_run0 :=
  box36653_11_gram110_run0_eq

private def box36653_11_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram110_run0 0 0 0 8 (174423483979417) false).map Grid.toRows)
private def box36653_11_gram110_left : Option (Grid 11) := box36653_11_gram110_leftRows.map Grid.ofRows
private theorem box36653_11_gram110_left_eq : splitChild? row36653Orientation.signs box36653_11_gram110_run0 0 0 0 8 (174423483979417) false = box36653_11_gram110_left := by decide +kernel

private def box36653_11_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram110_run0 0 0 0 8 (174423483979417) true).map Grid.toRows)
private def box36653_11_gram110_right : Option (Grid 11) := box36653_11_gram110_rightRows.map Grid.ofRows
private theorem box36653_11_gram110_right_eq : splitChild? row36653Orientation.signs box36653_11_gram110_run0 0 0 0 8 (174423483979417) true = box36653_11_gram110_right := by decide +kernel

private def box36653_11_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram110_left.bind (run row36653Orientation.signs 7 0x4210438053605310318081508210))).map Grid.toRows)
private def box36653_11_gram111_run0 : Option (Grid 11) := box36653_11_gram111_run0Rows.map Grid.ofRows
private theorem box36653_11_gram111_run0_eq : (box36653_11_gram110_left.bind (run row36653Orientation.signs 7 0x4210438053605310318081508210)) = box36653_11_gram111_run0 := by decide +kernel

private theorem box36653_11_gram111_run : box36653_11_gram110_left.bind (run row36653Orientation.signs 7 0x4210438053605310318081508210) = box36653_11_gram111_run0 :=
  box36653_11_gram111_run0_eq

private def box36653_11_gram111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram111_run0 0 0 5 8 (-124518222493662) false).map Grid.toRows)
private def box36653_11_gram111_left : Option (Grid 11) := box36653_11_gram111_leftRows.map Grid.ofRows
private theorem box36653_11_gram111_left_eq : splitChild? row36653Orientation.signs box36653_11_gram111_run0 0 0 5 8 (-124518222493662) false = box36653_11_gram111_left := by decide +kernel

private def box36653_11_gram111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram111_run0 0 0 5 8 (-124518222493662) true).map Grid.toRows)
private def box36653_11_gram111_right : Option (Grid 11) := box36653_11_gram111_rightRows.map Grid.ofRows
private theorem box36653_11_gram111_right_eq : splitChild? row36653Orientation.signs box36653_11_gram111_run0 0 0 5 8 (-124518222493662) true = box36653_11_gram111_right := by decide +kernel

private def box36653_11_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram111_left.bind (run row36653Orientation.signs 5 0x4380a685a28540856582))).map Grid.toRows)
private def box36653_11_gram112_run0 : Option (Grid 11) := box36653_11_gram112_run0Rows.map Grid.ofRows
private theorem box36653_11_gram112_run0_eq : (box36653_11_gram111_left.bind (run row36653Orientation.signs 5 0x4380a685a28540856582)) = box36653_11_gram112_run0 := by decide +kernel

private theorem box36653_11_gram112_run : box36653_11_gram111_left.bind (run row36653Orientation.signs 5 0x4380a685a28540856582) = box36653_11_gram112_run0 :=
  box36653_11_gram112_run0_eq

private def box36653_11_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram112_run0 0 0 0 5 (87089276379343) false).map Grid.toRows)
private def box36653_11_gram112_left : Option (Grid 11) := box36653_11_gram112_leftRows.map Grid.ofRows
private theorem box36653_11_gram112_left_eq : splitChild? row36653Orientation.signs box36653_11_gram112_run0 0 0 0 5 (87089276379343) false = box36653_11_gram112_left := by decide +kernel

private def box36653_11_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram112_run0 0 0 0 5 (87089276379343) true).map Grid.toRows)
private def box36653_11_gram112_right : Option (Grid 11) := box36653_11_gram112_rightRows.map Grid.ofRows
private theorem box36653_11_gram112_right_eq : splitChild? row36653Orientation.signs box36653_11_gram112_run0 0 0 0 5 (87089276379343) true = box36653_11_gram112_right := by decide +kernel

private def box36653_11_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram112_left.bind (run row36653Orientation.signs 8 0x83a5a385a3545431536063503150653053a860a8a083a052a3424231318081502150))).map Grid.toRows)
private def box36653_11_gram113_run0 : Option (Grid 11) := box36653_11_gram113_run0Rows.map Grid.ofRows
private theorem box36653_11_gram113_run0_eq : (box36653_11_gram112_left.bind (run row36653Orientation.signs 8 0x83a5a385a3545431536063503150653053a860a8a083a052a3424231318081502150)) = box36653_11_gram113_run0 := by decide +kernel

private def box36653_11_gram113_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram113_run0.bind (run row36653Orientation.signs 8 0x83a5a385a3545431536063503150653053a8))).map Grid.toRows)
private def box36653_11_gram113_run8 : Option (Grid 11) := box36653_11_gram113_run8Rows.map Grid.ofRows
private theorem box36653_11_gram113_run8_eq : (box36653_11_gram113_run0.bind (run row36653Orientation.signs 8 0x83a5a385a3545431536063503150653053a8)) = box36653_11_gram113_run8 := by decide +kernel

private def box36653_11_gram113_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram113_run8.bind (run row36653Orientation.signs 1 0x83a5))).map Grid.toRows)
private def box36653_11_gram113_run16 : Option (Grid 11) := box36653_11_gram113_run16Rows.map Grid.ofRows
private theorem box36653_11_gram113_run16_eq : (box36653_11_gram113_run8.bind (run row36653Orientation.signs 1 0x83a5)) = box36653_11_gram113_run16 := by decide +kernel

private theorem box36653_11_gram113_run : box36653_11_gram112_left.bind (run row36653Orientation.signs 17 0x83a5a385a3545431536063503150653053a860a8a083a052a3424231318081502150) = box36653_11_gram113_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x83a5a385a3545431536063503150653053a860a8a083a052a3424231318081502150 box36653_11_gram113_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x83a5a385a3545431536063503150653053a8 box36653_11_gram113_run8_eq (box36653_11_gram113_run16_eq))

def box36653_11_gram113 : Tree 11 := .close 17 0x83a5a385a3545431536063503150653053a860a8a083a052a3424231318081502150
private theorem box36653_11_gram113_checked : box36653_11_gram113.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram112_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram113_run (by decide +kernel)

private def box36653_11_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram112_right.bind (run row36653Orientation.signs 8 0x5032325053a832a8a34243805360821042104085605240512150))).map Grid.toRows)
private def box36653_11_gram114_run0 : Option (Grid 11) := box36653_11_gram114_run0Rows.map Grid.ofRows
private theorem box36653_11_gram114_run0_eq : (box36653_11_gram112_right.bind (run row36653Orientation.signs 8 0x5032325053a832a8a34243805360821042104085605240512150)) = box36653_11_gram114_run0 := by decide +kernel

private def box36653_11_gram114_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram114_run0.bind (run row36653Orientation.signs 5 0x5032325053a832a8a342))).map Grid.toRows)
private def box36653_11_gram114_run8 : Option (Grid 11) := box36653_11_gram114_run8Rows.map Grid.ofRows
private theorem box36653_11_gram114_run8_eq : (box36653_11_gram114_run0.bind (run row36653Orientation.signs 5 0x5032325053a832a8a342)) = box36653_11_gram114_run8 := by decide +kernel

private theorem box36653_11_gram114_run : box36653_11_gram112_right.bind (run row36653Orientation.signs 13 0x5032325053a832a8a34243805360821042104085605240512150) = box36653_11_gram114_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x5032325053a832a8a34243805360821042104085605240512150 box36653_11_gram114_run0_eq (box36653_11_gram114_run8_eq)

def box36653_11_gram114 : Tree 11 := .close 13 0x5032325053a832a8a34243805360821042104085605240512150
private theorem box36653_11_gram114_checked : box36653_11_gram114.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram112_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram114_run (by decide +kernel)

def box36653_11_gram112 : Tree 11 := .split 5 0x4380a685a28540856582 0 5 (87089276379343) box36653_11_gram113 box36653_11_gram114
private theorem box36653_11_gram112_checked : box36653_11_gram112.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram111_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram112_run box36653_11_gram112_left_eq box36653_11_gram112_right_eq box36653_11_gram113_checked box36653_11_gram114_checked

private def box36653_11_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram111_right.bind (run row36653Orientation.signs 1 0xa285))).map Grid.toRows)
private def box36653_11_gram115_run0 : Option (Grid 11) := box36653_11_gram115_run0Rows.map Grid.ofRows
private theorem box36653_11_gram115_run0_eq : (box36653_11_gram111_right.bind (run row36653Orientation.signs 1 0xa285)) = box36653_11_gram115_run0 := by decide +kernel

private theorem box36653_11_gram115_run : box36653_11_gram111_right.bind (run row36653Orientation.signs 1 0xa285) = box36653_11_gram115_run0 :=
  box36653_11_gram115_run0_eq

private def box36653_11_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram115_run0 0 0 0 5 (87089276379343) false).map Grid.toRows)
private def box36653_11_gram115_left : Option (Grid 11) := box36653_11_gram115_leftRows.map Grid.ofRows
private theorem box36653_11_gram115_left_eq : splitChild? row36653Orientation.signs box36653_11_gram115_run0 0 0 0 5 (87089276379343) false = box36653_11_gram115_left := by decide +kernel

private def box36653_11_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram115_run0 0 0 0 5 (87089276379343) true).map Grid.toRows)
private def box36653_11_gram115_right : Option (Grid 11) := box36653_11_gram115_rightRows.map Grid.ofRows
private theorem box36653_11_gram115_right_eq : splitChild? row36653Orientation.signs box36653_11_gram115_run0 0 0 0 5 (87089276379343) true = box36653_11_gram115_right := by decide +kernel

private def box36653_11_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram115_left.bind (run row36653Orientation.signs 8 0x853053a8a34242315380318081502150))).map Grid.toRows)
private def box36653_11_gram116_run0 : Option (Grid 11) := box36653_11_gram116_run0Rows.map Grid.ofRows
private theorem box36653_11_gram116_run0_eq : (box36653_11_gram115_left.bind (run row36653Orientation.signs 8 0x853053a8a34242315380318081502150)) = box36653_11_gram116_run0 := by decide +kernel

private theorem box36653_11_gram116_run : box36653_11_gram115_left.bind (run row36653Orientation.signs 8 0x853053a8a34242315380318081502150) = box36653_11_gram116_run0 :=
  box36653_11_gram116_run0_eq

def box36653_11_gram116 : Tree 11 := .close 8 0x853053a8a34242315380318081502150
private theorem box36653_11_gram116_checked : box36653_11_gram116.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram115_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram116_run (by decide +kernel)

private def box36653_11_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram115_right.bind (run row36653Orientation.signs 8 0x835053a8a321a1855380318081502150))).map Grid.toRows)
private def box36653_11_gram117_run0 : Option (Grid 11) := box36653_11_gram117_run0Rows.map Grid.ofRows
private theorem box36653_11_gram117_run0_eq : (box36653_11_gram115_right.bind (run row36653Orientation.signs 8 0x835053a8a321a1855380318081502150)) = box36653_11_gram117_run0 := by decide +kernel

private theorem box36653_11_gram117_run : box36653_11_gram115_right.bind (run row36653Orientation.signs 8 0x835053a8a321a1855380318081502150) = box36653_11_gram117_run0 :=
  box36653_11_gram117_run0_eq

def box36653_11_gram117 : Tree 11 := .close 8 0x835053a8a321a1855380318081502150
private theorem box36653_11_gram117_checked : box36653_11_gram117.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram115_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram117_run (by decide +kernel)

def box36653_11_gram115 : Tree 11 := .split 1 0xa285 0 5 (87089276379343) box36653_11_gram116 box36653_11_gram117
private theorem box36653_11_gram115_checked : box36653_11_gram115.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram111_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram115_run box36653_11_gram115_left_eq box36653_11_gram115_right_eq box36653_11_gram116_checked box36653_11_gram117_checked

def box36653_11_gram111 : Tree 11 := .split 7 0x4210438053605310318081508210 5 8 (-124518222493662) box36653_11_gram112 box36653_11_gram115
private theorem box36653_11_gram111_checked : box36653_11_gram111.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram110_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram111_run box36653_11_gram111_left_eq box36653_11_gram111_right_eq box36653_11_gram112_checked box36653_11_gram115_checked

private def box36653_11_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram110_right.bind (run row36653Orientation.signs 8 0x532053a832a8a3545431315053a8a34243805360531042104286a28540834380318081308210))).map Grid.toRows)
private def box36653_11_gram118_run0 : Option (Grid 11) := box36653_11_gram118_run0Rows.map Grid.ofRows
private theorem box36653_11_gram118_run0_eq : (box36653_11_gram110_right.bind (run row36653Orientation.signs 8 0x532053a832a8a3545431315053a8a34243805360531042104286a28540834380318081308210)) = box36653_11_gram118_run0 := by decide +kernel

private def box36653_11_gram118_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram118_run0.bind (run row36653Orientation.signs 8 0x532053a832a8a3545431315053a8a342438053605310))).map Grid.toRows)
private def box36653_11_gram118_run8 : Option (Grid 11) := box36653_11_gram118_run8Rows.map Grid.ofRows
private theorem box36653_11_gram118_run8_eq : (box36653_11_gram118_run0.bind (run row36653Orientation.signs 8 0x532053a832a8a3545431315053a8a342438053605310)) = box36653_11_gram118_run8 := by decide +kernel

private def box36653_11_gram118_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram118_run8.bind (run row36653Orientation.signs 3 0x532053a832a8))).map Grid.toRows)
private def box36653_11_gram118_run16 : Option (Grid 11) := box36653_11_gram118_run16Rows.map Grid.ofRows
private theorem box36653_11_gram118_run16_eq : (box36653_11_gram118_run8.bind (run row36653Orientation.signs 3 0x532053a832a8)) = box36653_11_gram118_run16 := by decide +kernel

private theorem box36653_11_gram118_run : box36653_11_gram110_right.bind (run row36653Orientation.signs 19 0x532053a832a8a3545431315053a8a34243805360531042104286a28540834380318081308210) = box36653_11_gram118_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x532053a832a8a3545431315053a8a34243805360531042104286a28540834380318081308210 box36653_11_gram118_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x532053a832a8a3545431315053a8a342438053605310 box36653_11_gram118_run8_eq (box36653_11_gram118_run16_eq))

def box36653_11_gram118 : Tree 11 := .close 19 0x532053a832a8a3545431315053a8a34243805360531042104286a28540834380318081308210
private theorem box36653_11_gram118_checked : box36653_11_gram118.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram110_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram118_run (by decide +kernel)

def box36653_11_gram110 : Tree 11 := .split 1 0x2150 0 8 (174423483979417) box36653_11_gram111 box36653_11_gram118
private theorem box36653_11_gram110_checked : box36653_11_gram110.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram104_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram110_run box36653_11_gram110_left_eq box36653_11_gram110_right_eq box36653_11_gram111_checked box36653_11_gram118_checked

def box36653_11_gram104 : Tree 11 := .split 1 0x53a8 0 5 (74612961007904) box36653_11_gram105 box36653_11_gram110
private theorem box36653_11_gram104_checked : box36653_11_gram104.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram96_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram104_run box36653_11_gram104_left_eq box36653_11_gram104_right_eq box36653_11_gram105_checked box36653_11_gram110_checked

def box36653_11_gram96 : Tree 11 := .split 4 0x6083408381308210 5 8 (-149470853236540) box36653_11_gram97 box36653_11_gram104
private theorem box36653_11_gram96_checked : box36653_11_gram96.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram68_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram96_run box36653_11_gram96_left_eq box36653_11_gram96_right_eq box36653_11_gram97_checked box36653_11_gram104_checked

def box36653_11_gram68 : Tree 11 := .split 1 0x2150 0 8 (149470853236539) box36653_11_gram69 box36653_11_gram96
private theorem box36653_11_gram68_checked : box36653_11_gram68.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram60_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram68_run box36653_11_gram68_left_eq box36653_11_gram68_right_eq box36653_11_gram69_checked box36653_11_gram96_checked

def box36653_11_gram60 : Tree 11 := .split 0 0x0 0 5 (49660330265026) box36653_11_gram61 box36653_11_gram68
private theorem box36653_11_gram60_checked : box36653_11_gram60.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram59_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram60_run box36653_11_gram60_left_eq box36653_11_gram60_right_eq box36653_11_gram61_checked box36653_11_gram68_checked

private theorem box36653_11_gram119_run : box36653_11_gram59_right.bind (run row36653Orientation.signs 0 0x0) = box36653_11_gram59_right :=
  run_from_zero row36653Orientation.signs 0 box36653_11_gram59_right

private def box36653_11_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram59_right 0 0 0 5 (49660330265026) false).map Grid.toRows)
private def box36653_11_gram119_left : Option (Grid 11) := box36653_11_gram119_leftRows.map Grid.ofRows
private theorem box36653_11_gram119_left_eq : splitChild? row36653Orientation.signs box36653_11_gram59_right 0 0 0 5 (49660330265026) false = box36653_11_gram119_left := by decide +kernel

private def box36653_11_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram59_right 0 0 0 5 (49660330265026) true).map Grid.toRows)
private def box36653_11_gram119_right : Option (Grid 11) := box36653_11_gram119_rightRows.map Grid.ofRows
private theorem box36653_11_gram119_right_eq : splitChild? row36653Orientation.signs box36653_11_gram59_right 0 0 0 5 (49660330265026) true = box36653_11_gram119_right := by decide +kernel

private def box36653_11_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram119_left.bind (run row36653Orientation.signs 6 0x502121505021405121505320))).map Grid.toRows)
private def box36653_11_gram120_run0 : Option (Grid 11) := box36653_11_gram120_run0Rows.map Grid.ofRows
private theorem box36653_11_gram120_run0_eq : (box36653_11_gram119_left.bind (run row36653Orientation.signs 6 0x502121505021405121505320)) = box36653_11_gram120_run0 := by decide +kernel

private theorem box36653_11_gram120_run : box36653_11_gram119_left.bind (run row36653Orientation.signs 6 0x502121505021405121505320) = box36653_11_gram120_run0 :=
  box36653_11_gram120_run0_eq

private def box36653_11_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram120_run0 0 0 0 8 (149470853236539) false).map Grid.toRows)
private def box36653_11_gram120_left : Option (Grid 11) := box36653_11_gram120_leftRows.map Grid.ofRows
private theorem box36653_11_gram120_left_eq : splitChild? row36653Orientation.signs box36653_11_gram120_run0 0 0 0 8 (149470853236539) false = box36653_11_gram120_left := by decide +kernel

private def box36653_11_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram120_run0 0 0 0 8 (149470853236539) true).map Grid.toRows)
private def box36653_11_gram120_right : Option (Grid 11) := box36653_11_gram120_rightRows.map Grid.ofRows
private theorem box36653_11_gram120_right_eq : splitChild? row36653Orientation.signs box36653_11_gram120_run0 0 0 0 8 (149470853236539) true = box36653_11_gram120_right := by decide +kernel

private def box36653_11_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram120_left.bind (run row36653Orientation.signs 2 0x50212150))).map Grid.toRows)
private def box36653_11_gram121_run0 : Option (Grid 11) := box36653_11_gram121_run0Rows.map Grid.ofRows
private theorem box36653_11_gram121_run0_eq : (box36653_11_gram120_left.bind (run row36653Orientation.signs 2 0x50212150)) = box36653_11_gram121_run0 := by decide +kernel

private theorem box36653_11_gram121_run : box36653_11_gram120_left.bind (run row36653Orientation.signs 2 0x50212150) = box36653_11_gram121_run0 :=
  box36653_11_gram121_run0_eq

private def box36653_11_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram121_run0 0 0 5 8 (-49660330265027) false).map Grid.toRows)
private def box36653_11_gram121_left : Option (Grid 11) := box36653_11_gram121_leftRows.map Grid.ofRows
private theorem box36653_11_gram121_left_eq : splitChild? row36653Orientation.signs box36653_11_gram121_run0 0 0 5 8 (-49660330265027) false = box36653_11_gram121_left := by decide +kernel

private def box36653_11_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram121_run0 0 0 5 8 (-49660330265027) true).map Grid.toRows)
private def box36653_11_gram121_right : Option (Grid 11) := box36653_11_gram121_rightRows.map Grid.ofRows
private theorem box36653_11_gram121_right_eq : splitChild? row36653Orientation.signs box36653_11_gram121_run0 0 0 5 8 (-49660330265027) true = box36653_11_gram121_right := by decide +kernel

private def box36653_11_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram121_left.bind (run row36653Orientation.signs 3 0x853053a85380))).map Grid.toRows)
private def box36653_11_gram122_run0 : Option (Grid 11) := box36653_11_gram122_run0Rows.map Grid.ofRows
private theorem box36653_11_gram122_run0_eq : (box36653_11_gram121_left.bind (run row36653Orientation.signs 3 0x853053a85380)) = box36653_11_gram122_run0 := by decide +kernel

private theorem box36653_11_gram122_run : box36653_11_gram121_left.bind (run row36653Orientation.signs 3 0x853053a85380) = box36653_11_gram122_run0 :=
  box36653_11_gram122_run0_eq

def box36653_11_gram122 : Tree 11 := .close 3 0x853053a85380
private theorem box36653_11_gram122_checked : box36653_11_gram122.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram121_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram122_run (by decide +kernel)

private def box36653_11_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram121_right.bind (run row36653Orientation.signs 8 0x4083405154804350853053a8408540515480))).map Grid.toRows)
private def box36653_11_gram123_run0 : Option (Grid 11) := box36653_11_gram123_run0Rows.map Grid.ofRows
private theorem box36653_11_gram123_run0_eq : (box36653_11_gram121_right.bind (run row36653Orientation.signs 8 0x4083405154804350853053a8408540515480)) = box36653_11_gram123_run0 := by decide +kernel

private def box36653_11_gram123_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram123_run0.bind (run row36653Orientation.signs 1 0x4083))).map Grid.toRows)
private def box36653_11_gram123_run8 : Option (Grid 11) := box36653_11_gram123_run8Rows.map Grid.ofRows
private theorem box36653_11_gram123_run8_eq : (box36653_11_gram123_run0.bind (run row36653Orientation.signs 1 0x4083)) = box36653_11_gram123_run8 := by decide +kernel

private theorem box36653_11_gram123_run : box36653_11_gram121_right.bind (run row36653Orientation.signs 9 0x4083405154804350853053a8408540515480) = box36653_11_gram123_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x4083405154804350853053a8408540515480 box36653_11_gram123_run0_eq (box36653_11_gram123_run8_eq)

def box36653_11_gram123 : Tree 11 := .close 9 0x4083405154804350853053a8408540515480
private theorem box36653_11_gram123_checked : box36653_11_gram123.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram121_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram123_run (by decide +kernel)

def box36653_11_gram121 : Tree 11 := .split 2 0x50212150 5 8 (-49660330265027) box36653_11_gram122 box36653_11_gram123
private theorem box36653_11_gram121_checked : box36653_11_gram121.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram120_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram121_run box36653_11_gram121_left_eq box36653_11_gram121_right_eq box36653_11_gram122_checked box36653_11_gram123_checked

private theorem box36653_11_gram124_run : box36653_11_gram120_right.bind (run row36653Orientation.signs 0 0x0) = box36653_11_gram120_right :=
  run_from_zero row36653Orientation.signs 0 box36653_11_gram120_right

private def box36653_11_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram120_right 0 0 5 8 (-49660330265027) false).map Grid.toRows)
private def box36653_11_gram124_left : Option (Grid 11) := box36653_11_gram124_leftRows.map Grid.ofRows
private theorem box36653_11_gram124_left_eq : splitChild? row36653Orientation.signs box36653_11_gram120_right 0 0 5 8 (-49660330265027) false = box36653_11_gram124_left := by decide +kernel

private def box36653_11_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram120_right 0 0 5 8 (-49660330265027) true).map Grid.toRows)
private def box36653_11_gram124_right : Option (Grid 11) := box36653_11_gram124_rightRows.map Grid.ofRows
private theorem box36653_11_gram124_right_eq : splitChild? row36653Orientation.signs box36653_11_gram120_right 0 0 5 8 (-49660330265027) true = box36653_11_gram124_right := by decide +kernel

private def box36653_11_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram124_left.bind (run row36653Orientation.signs 3 0x853053a85380))).map Grid.toRows)
private def box36653_11_gram125_run0 : Option (Grid 11) := box36653_11_gram125_run0Rows.map Grid.ofRows
private theorem box36653_11_gram125_run0_eq : (box36653_11_gram124_left.bind (run row36653Orientation.signs 3 0x853053a85380)) = box36653_11_gram125_run0 := by decide +kernel

private theorem box36653_11_gram125_run : box36653_11_gram124_left.bind (run row36653Orientation.signs 3 0x853053a85380) = box36653_11_gram125_run0 :=
  box36653_11_gram125_run0_eq

def box36653_11_gram125 : Tree 11 := .close 3 0x853053a85380
private theorem box36653_11_gram125_checked : box36653_11_gram125.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram124_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram125_run (by decide +kernel)

private def box36653_11_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram124_right.bind (run row36653Orientation.signs 2 0x853053a8))).map Grid.toRows)
private def box36653_11_gram126_run0 : Option (Grid 11) := box36653_11_gram126_run0Rows.map Grid.ofRows
private theorem box36653_11_gram126_run0_eq : (box36653_11_gram124_right.bind (run row36653Orientation.signs 2 0x853053a8)) = box36653_11_gram126_run0 := by decide +kernel

private theorem box36653_11_gram126_run : box36653_11_gram124_right.bind (run row36653Orientation.signs 2 0x853053a8) = box36653_11_gram126_run0 :=
  box36653_11_gram126_run0_eq

def box36653_11_gram126 : Tree 11 := .close 2 0x853053a8
private theorem box36653_11_gram126_checked : box36653_11_gram126.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram124_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram126_run (by decide +kernel)

def box36653_11_gram124 : Tree 11 := .split 0 0x0 5 8 (-49660330265027) box36653_11_gram125 box36653_11_gram126
private theorem box36653_11_gram124_checked : box36653_11_gram124.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram120_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram124_run box36653_11_gram124_left_eq box36653_11_gram124_right_eq box36653_11_gram125_checked box36653_11_gram126_checked

def box36653_11_gram120 : Tree 11 := .split 6 0x502121505021405121505320 0 8 (149470853236539) box36653_11_gram121 box36653_11_gram124
private theorem box36653_11_gram120_checked : box36653_11_gram120.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram119_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram120_run box36653_11_gram120_left_eq box36653_11_gram120_right_eq box36653_11_gram121_checked box36653_11_gram124_checked

private def box36653_11_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram119_right.bind (run row36653Orientation.signs 2 0x40512150))).map Grid.toRows)
private def box36653_11_gram127_run0 : Option (Grid 11) := box36653_11_gram127_run0Rows.map Grid.ofRows
private theorem box36653_11_gram127_run0_eq : (box36653_11_gram119_right.bind (run row36653Orientation.signs 2 0x40512150)) = box36653_11_gram127_run0 := by decide +kernel

private theorem box36653_11_gram127_run : box36653_11_gram119_right.bind (run row36653Orientation.signs 2 0x40512150) = box36653_11_gram127_run0 :=
  box36653_11_gram127_run0_eq

private def box36653_11_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram127_run0 0 0 0 8 (149470853236539) false).map Grid.toRows)
private def box36653_11_gram127_left : Option (Grid 11) := box36653_11_gram127_leftRows.map Grid.ofRows
private theorem box36653_11_gram127_left_eq : splitChild? row36653Orientation.signs box36653_11_gram127_run0 0 0 0 8 (149470853236539) false = box36653_11_gram127_left := by decide +kernel

private def box36653_11_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram127_run0 0 0 0 8 (149470853236539) true).map Grid.toRows)
private def box36653_11_gram127_right : Option (Grid 11) := box36653_11_gram127_rightRows.map Grid.ofRows
private theorem box36653_11_gram127_right_eq : splitChild? row36653Orientation.signs box36653_11_gram127_run0 0 0 0 8 (149470853236539) true = box36653_11_gram127_right := by decide +kernel

private theorem box36653_11_gram128_run : box36653_11_gram127_left.bind (run row36653Orientation.signs 0 0x0) = box36653_11_gram127_left :=
  run_from_zero row36653Orientation.signs 0 box36653_11_gram127_left

private def box36653_11_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram127_left 0 0 5 8 (-49660330265027) false).map Grid.toRows)
private def box36653_11_gram128_left : Option (Grid 11) := box36653_11_gram128_leftRows.map Grid.ofRows
private theorem box36653_11_gram128_left_eq : splitChild? row36653Orientation.signs box36653_11_gram127_left 0 0 5 8 (-49660330265027) false = box36653_11_gram128_left := by decide +kernel

private def box36653_11_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram127_left 0 0 5 8 (-49660330265027) true).map Grid.toRows)
private def box36653_11_gram128_right : Option (Grid 11) := box36653_11_gram128_rightRows.map Grid.ofRows
private theorem box36653_11_gram128_right_eq : splitChild? row36653Orientation.signs box36653_11_gram127_left 0 0 5 8 (-49660330265027) true = box36653_11_gram128_right := by decide +kernel

private def box36653_11_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram128_left.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_11_gram129_run0 : Option (Grid 11) := box36653_11_gram129_run0Rows.map Grid.ofRows
private theorem box36653_11_gram129_run0_eq : (box36653_11_gram128_left.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_11_gram129_run0 := by decide +kernel

private theorem box36653_11_gram129_run : box36653_11_gram128_left.bind (run row36653Orientation.signs 1 0x53a8) = box36653_11_gram129_run0 :=
  box36653_11_gram129_run0_eq

private def box36653_11_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram129_run0 0 0 0 5 (74612961007904) false).map Grid.toRows)
private def box36653_11_gram129_left : Option (Grid 11) := box36653_11_gram129_leftRows.map Grid.ofRows
private theorem box36653_11_gram129_left_eq : splitChild? row36653Orientation.signs box36653_11_gram129_run0 0 0 0 5 (74612961007904) false = box36653_11_gram129_left := by decide +kernel

private def box36653_11_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram129_run0 0 0 0 5 (74612961007904) true).map Grid.toRows)
private def box36653_11_gram129_right : Option (Grid 11) := box36653_11_gram129_rightRows.map Grid.ofRows
private theorem box36653_11_gram129_right_eq : splitChild? row36653Orientation.signs box36653_11_gram129_run0 0 0 0 5 (74612961007904) true = box36653_11_gram129_right := by decide +kernel

private def box36653_11_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram129_left.bind (run row36653Orientation.signs 1 0x5320))).map Grid.toRows)
private def box36653_11_gram130_run0 : Option (Grid 11) := box36653_11_gram130_run0Rows.map Grid.ofRows
private theorem box36653_11_gram130_run0_eq : (box36653_11_gram129_left.bind (run row36653Orientation.signs 1 0x5320)) = box36653_11_gram130_run0 := by decide +kernel

private theorem box36653_11_gram130_run : box36653_11_gram129_left.bind (run row36653Orientation.signs 1 0x5320) = box36653_11_gram130_run0 :=
  box36653_11_gram130_run0_eq

private def box36653_11_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram130_run0 0 0 0 8 (124518222493661) false).map Grid.toRows)
private def box36653_11_gram130_left : Option (Grid 11) := box36653_11_gram130_leftRows.map Grid.ofRows
private theorem box36653_11_gram130_left_eq : splitChild? row36653Orientation.signs box36653_11_gram130_run0 0 0 0 8 (124518222493661) false = box36653_11_gram130_left := by decide +kernel

private def box36653_11_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram130_run0 0 0 0 8 (124518222493661) true).map Grid.toRows)
private def box36653_11_gram130_right : Option (Grid 11) := box36653_11_gram130_rightRows.map Grid.ofRows
private theorem box36653_11_gram130_right_eq : splitChild? row36653Orientation.signs box36653_11_gram130_run0 0 0 0 8 (124518222493661) true = box36653_11_gram130_right := by decide +kernel

private def box36653_11_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram130_left.bind (run row36653Orientation.signs 2 0x80535380))).map Grid.toRows)
private def box36653_11_gram131_run0 : Option (Grid 11) := box36653_11_gram131_run0Rows.map Grid.ofRows
private theorem box36653_11_gram131_run0_eq : (box36653_11_gram130_left.bind (run row36653Orientation.signs 2 0x80535380)) = box36653_11_gram131_run0 := by decide +kernel

private theorem box36653_11_gram131_run : box36653_11_gram130_left.bind (run row36653Orientation.signs 2 0x80535380) = box36653_11_gram131_run0 :=
  box36653_11_gram131_run0_eq

def box36653_11_gram131 : Tree 11 := .close 2 0x80535380
private theorem box36653_11_gram131_checked : box36653_11_gram131.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram130_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram131_run (by decide +kernel)

private def box36653_11_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram130_right.bind (run row36653Orientation.signs 2 0x80535380))).map Grid.toRows)
private def box36653_11_gram132_run0 : Option (Grid 11) := box36653_11_gram132_run0Rows.map Grid.ofRows
private theorem box36653_11_gram132_run0_eq : (box36653_11_gram130_right.bind (run row36653Orientation.signs 2 0x80535380)) = box36653_11_gram132_run0 := by decide +kernel

private theorem box36653_11_gram132_run : box36653_11_gram130_right.bind (run row36653Orientation.signs 2 0x80535380) = box36653_11_gram132_run0 :=
  box36653_11_gram132_run0_eq

def box36653_11_gram132 : Tree 11 := .close 2 0x80535380
private theorem box36653_11_gram132_checked : box36653_11_gram132.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram130_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram132_run (by decide +kernel)

def box36653_11_gram130 : Tree 11 := .split 1 0x5320 0 8 (124518222493661) box36653_11_gram131 box36653_11_gram132
private theorem box36653_11_gram130_checked : box36653_11_gram130.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram129_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram130_run box36653_11_gram130_left_eq box36653_11_gram130_right_eq box36653_11_gram131_checked box36653_11_gram132_checked

private theorem box36653_11_gram133_run : box36653_11_gram129_right.bind (run row36653Orientation.signs 0 0x0) = box36653_11_gram129_right :=
  run_from_zero row36653Orientation.signs 0 box36653_11_gram129_right

private def box36653_11_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram129_right 0 0 0 8 (124518222493661) false).map Grid.toRows)
private def box36653_11_gram133_left : Option (Grid 11) := box36653_11_gram133_leftRows.map Grid.ofRows
private theorem box36653_11_gram133_left_eq : splitChild? row36653Orientation.signs box36653_11_gram129_right 0 0 0 8 (124518222493661) false = box36653_11_gram133_left := by decide +kernel

private def box36653_11_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram129_right 0 0 0 8 (124518222493661) true).map Grid.toRows)
private def box36653_11_gram133_right : Option (Grid 11) := box36653_11_gram133_rightRows.map Grid.ofRows
private theorem box36653_11_gram133_right_eq : splitChild? row36653Orientation.signs box36653_11_gram129_right 0 0 0 8 (124518222493661) true = box36653_11_gram133_right := by decide +kernel

private def box36653_11_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram133_left.bind (run row36653Orientation.signs 3 0x531031808150))).map Grid.toRows)
private def box36653_11_gram134_run0 : Option (Grid 11) := box36653_11_gram134_run0Rows.map Grid.ofRows
private theorem box36653_11_gram134_run0_eq : (box36653_11_gram133_left.bind (run row36653Orientation.signs 3 0x531031808150)) = box36653_11_gram134_run0 := by decide +kernel

private theorem box36653_11_gram134_run : box36653_11_gram133_left.bind (run row36653Orientation.signs 3 0x531031808150) = box36653_11_gram134_run0 :=
  box36653_11_gram134_run0_eq

private def box36653_11_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram134_run0 0 0 5 8 (-74612961007905) false).map Grid.toRows)
private def box36653_11_gram134_left : Option (Grid 11) := box36653_11_gram134_leftRows.map Grid.ofRows
private theorem box36653_11_gram134_left_eq : splitChild? row36653Orientation.signs box36653_11_gram134_run0 0 0 5 8 (-74612961007905) false = box36653_11_gram134_left := by decide +kernel

private def box36653_11_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram134_run0 0 0 5 8 (-74612961007905) true).map Grid.toRows)
private def box36653_11_gram134_right : Option (Grid 11) := box36653_11_gram134_rightRows.map Grid.ofRows
private theorem box36653_11_gram134_right_eq : splitChild? row36653Orientation.signs box36653_11_gram134_run0 0 0 5 8 (-74612961007905) true = box36653_11_gram134_right := by decide +kernel

private def box36653_11_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram134_left.bind (run row36653Orientation.signs 3 0x53a8a3855380))).map Grid.toRows)
private def box36653_11_gram135_run0 : Option (Grid 11) := box36653_11_gram135_run0Rows.map Grid.ofRows
private theorem box36653_11_gram135_run0_eq : (box36653_11_gram134_left.bind (run row36653Orientation.signs 3 0x53a8a3855380)) = box36653_11_gram135_run0 := by decide +kernel

private theorem box36653_11_gram135_run : box36653_11_gram134_left.bind (run row36653Orientation.signs 3 0x53a8a3855380) = box36653_11_gram135_run0 :=
  box36653_11_gram135_run0_eq

def box36653_11_gram135 : Tree 11 := .close 3 0x53a8a3855380
private theorem box36653_11_gram135_checked : box36653_11_gram135.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram134_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram135_run (by decide +kernel)

private def box36653_11_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram134_right.bind (run row36653Orientation.signs 3 0x53a8a3855380))).map Grid.toRows)
private def box36653_11_gram136_run0 : Option (Grid 11) := box36653_11_gram136_run0Rows.map Grid.ofRows
private theorem box36653_11_gram136_run0_eq : (box36653_11_gram134_right.bind (run row36653Orientation.signs 3 0x53a8a3855380)) = box36653_11_gram136_run0 := by decide +kernel

private theorem box36653_11_gram136_run : box36653_11_gram134_right.bind (run row36653Orientation.signs 3 0x53a8a3855380) = box36653_11_gram136_run0 :=
  box36653_11_gram136_run0_eq

def box36653_11_gram136 : Tree 11 := .close 3 0x53a8a3855380
private theorem box36653_11_gram136_checked : box36653_11_gram136.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram134_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram136_run (by decide +kernel)

def box36653_11_gram134 : Tree 11 := .split 3 0x531031808150 5 8 (-74612961007905) box36653_11_gram135 box36653_11_gram136
private theorem box36653_11_gram134_checked : box36653_11_gram134.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram133_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram134_run box36653_11_gram134_left_eq box36653_11_gram134_right_eq box36653_11_gram135_checked box36653_11_gram136_checked

private def box36653_11_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram133_right.bind (run row36653Orientation.signs 2 0x53103180))).map Grid.toRows)
private def box36653_11_gram137_run0 : Option (Grid 11) := box36653_11_gram137_run0Rows.map Grid.ofRows
private theorem box36653_11_gram137_run0_eq : (box36653_11_gram133_right.bind (run row36653Orientation.signs 2 0x53103180)) = box36653_11_gram137_run0 := by decide +kernel

private theorem box36653_11_gram137_run : box36653_11_gram133_right.bind (run row36653Orientation.signs 2 0x53103180) = box36653_11_gram137_run0 :=
  box36653_11_gram137_run0_eq

private def box36653_11_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram137_run0 0 0 5 8 (-74612961007905) false).map Grid.toRows)
private def box36653_11_gram137_left : Option (Grid 11) := box36653_11_gram137_leftRows.map Grid.ofRows
private theorem box36653_11_gram137_left_eq : splitChild? row36653Orientation.signs box36653_11_gram137_run0 0 0 5 8 (-74612961007905) false = box36653_11_gram137_left := by decide +kernel

private def box36653_11_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram137_run0 0 0 5 8 (-74612961007905) true).map Grid.toRows)
private def box36653_11_gram137_right : Option (Grid 11) := box36653_11_gram137_rightRows.map Grid.ofRows
private theorem box36653_11_gram137_right_eq : splitChild? row36653Orientation.signs box36653_11_gram137_run0 0 0 5 8 (-74612961007905) true = box36653_11_gram137_right := by decide +kernel

private def box36653_11_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram137_left.bind (run row36653Orientation.signs 3 0x53a8a3855380))).map Grid.toRows)
private def box36653_11_gram138_run0 : Option (Grid 11) := box36653_11_gram138_run0Rows.map Grid.ofRows
private theorem box36653_11_gram138_run0_eq : (box36653_11_gram137_left.bind (run row36653Orientation.signs 3 0x53a8a3855380)) = box36653_11_gram138_run0 := by decide +kernel

private theorem box36653_11_gram138_run : box36653_11_gram137_left.bind (run row36653Orientation.signs 3 0x53a8a3855380) = box36653_11_gram138_run0 :=
  box36653_11_gram138_run0_eq

def box36653_11_gram138 : Tree 11 := .close 3 0x53a8a3855380
private theorem box36653_11_gram138_checked : box36653_11_gram138.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram137_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram138_run (by decide +kernel)

private def box36653_11_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram137_right.bind (run row36653Orientation.signs 3 0x53a8a3855380))).map Grid.toRows)
private def box36653_11_gram139_run0 : Option (Grid 11) := box36653_11_gram139_run0Rows.map Grid.ofRows
private theorem box36653_11_gram139_run0_eq : (box36653_11_gram137_right.bind (run row36653Orientation.signs 3 0x53a8a3855380)) = box36653_11_gram139_run0 := by decide +kernel

private theorem box36653_11_gram139_run : box36653_11_gram137_right.bind (run row36653Orientation.signs 3 0x53a8a3855380) = box36653_11_gram139_run0 :=
  box36653_11_gram139_run0_eq

def box36653_11_gram139 : Tree 11 := .close 3 0x53a8a3855380
private theorem box36653_11_gram139_checked : box36653_11_gram139.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram137_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram139_run (by decide +kernel)

def box36653_11_gram137 : Tree 11 := .split 2 0x53103180 5 8 (-74612961007905) box36653_11_gram138 box36653_11_gram139
private theorem box36653_11_gram137_checked : box36653_11_gram137.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram133_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram137_run box36653_11_gram137_left_eq box36653_11_gram137_right_eq box36653_11_gram138_checked box36653_11_gram139_checked

def box36653_11_gram133 : Tree 11 := .split 0 0x0 0 8 (124518222493661) box36653_11_gram134 box36653_11_gram137
private theorem box36653_11_gram133_checked : box36653_11_gram133.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram129_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram133_run box36653_11_gram133_left_eq box36653_11_gram133_right_eq box36653_11_gram134_checked box36653_11_gram137_checked

def box36653_11_gram129 : Tree 11 := .split 1 0x53a8 0 5 (74612961007904) box36653_11_gram130 box36653_11_gram133
private theorem box36653_11_gram129_checked : box36653_11_gram129.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram128_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram129_run box36653_11_gram129_left_eq box36653_11_gram129_right_eq box36653_11_gram130_checked box36653_11_gram133_checked

private def box36653_11_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram128_right.bind (run row36653Orientation.signs 2 0x53a8a285))).map Grid.toRows)
private def box36653_11_gram140_run0 : Option (Grid 11) := box36653_11_gram140_run0Rows.map Grid.ofRows
private theorem box36653_11_gram140_run0_eq : (box36653_11_gram128_right.bind (run row36653Orientation.signs 2 0x53a8a285)) = box36653_11_gram140_run0 := by decide +kernel

private theorem box36653_11_gram140_run : box36653_11_gram128_right.bind (run row36653Orientation.signs 2 0x53a8a285) = box36653_11_gram140_run0 :=
  box36653_11_gram140_run0_eq

private def box36653_11_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram140_run0 0 0 0 5 (74612961007904) false).map Grid.toRows)
private def box36653_11_gram140_left : Option (Grid 11) := box36653_11_gram140_leftRows.map Grid.ofRows
private theorem box36653_11_gram140_left_eq : splitChild? row36653Orientation.signs box36653_11_gram140_run0 0 0 0 5 (74612961007904) false = box36653_11_gram140_left := by decide +kernel

private def box36653_11_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram140_run0 0 0 0 5 (74612961007904) true).map Grid.toRows)
private def box36653_11_gram140_right : Option (Grid 11) := box36653_11_gram140_rightRows.map Grid.ofRows
private theorem box36653_11_gram140_right_eq : splitChild? row36653Orientation.signs box36653_11_gram140_run0 0 0 0 5 (74612961007904) true = box36653_11_gram140_right := by decide +kernel

private def box36653_11_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram140_left.bind (run row36653Orientation.signs 8 0xa45154a0a45040a54085a08340515480a3858053a0524051548053805320))).map Grid.toRows)
private def box36653_11_gram141_run0 : Option (Grid 11) := box36653_11_gram141_run0Rows.map Grid.ofRows
private theorem box36653_11_gram141_run0_eq : (box36653_11_gram140_left.bind (run row36653Orientation.signs 8 0xa45154a0a45040a54085a08340515480a3858053a0524051548053805320)) = box36653_11_gram141_run0 := by decide +kernel

private def box36653_11_gram141_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram141_run0.bind (run row36653Orientation.signs 7 0xa45154a0a45040a54085a0834051))).map Grid.toRows)
private def box36653_11_gram141_run8 : Option (Grid 11) := box36653_11_gram141_run8Rows.map Grid.ofRows
private theorem box36653_11_gram141_run8_eq : (box36653_11_gram141_run0.bind (run row36653Orientation.signs 7 0xa45154a0a45040a54085a0834051)) = box36653_11_gram141_run8 := by decide +kernel

private theorem box36653_11_gram141_run : box36653_11_gram140_left.bind (run row36653Orientation.signs 15 0xa45154a0a45040a54085a08340515480a3858053a0524051548053805320) = box36653_11_gram141_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0xa45154a0a45040a54085a08340515480a3858053a0524051548053805320 box36653_11_gram141_run0_eq (box36653_11_gram141_run8_eq)

def box36653_11_gram141 : Tree 11 := .close 15 0xa45154a0a45040a54085a08340515480a3858053a0524051548053805320
private theorem box36653_11_gram141_checked : box36653_11_gram141.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram140_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram141_run (by decide +kernel)

private def box36653_11_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram140_right.bind (run row36653Orientation.signs 8 0xa43040a5438585a4a05454a1a45154a04380a450a150a054a083405154a0a340a154a054405154a04380a08340515480a385a0524051548053805320))).map Grid.toRows)
private def box36653_11_gram142_run0 : Option (Grid 11) := box36653_11_gram142_run0Rows.map Grid.ofRows
private theorem box36653_11_gram142_run0_eq : (box36653_11_gram140_right.bind (run row36653Orientation.signs 8 0xa43040a5438585a4a05454a1a45154a04380a450a150a054a083405154a0a340a154a054405154a04380a08340515480a385a0524051548053805320)) = box36653_11_gram142_run0 := by decide +kernel

private def box36653_11_gram142_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram142_run0.bind (run row36653Orientation.signs 8 0xa43040a5438585a4a05454a1a45154a04380a450a150a054a083405154a0a340a154a054405154a04380a083))).map Grid.toRows)
private def box36653_11_gram142_run8 : Option (Grid 11) := box36653_11_gram142_run8Rows.map Grid.ofRows
private theorem box36653_11_gram142_run8_eq : (box36653_11_gram142_run0.bind (run row36653Orientation.signs 8 0xa43040a5438585a4a05454a1a45154a04380a450a150a054a083405154a0a340a154a054405154a04380a083)) = box36653_11_gram142_run8 := by decide +kernel

private def box36653_11_gram142_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram142_run8.bind (run row36653Orientation.signs 8 0xa43040a5438585a4a05454a1a45154a04380a450a150a054a0834051))).map Grid.toRows)
private def box36653_11_gram142_run16 : Option (Grid 11) := box36653_11_gram142_run16Rows.map Grid.ofRows
private theorem box36653_11_gram142_run16_eq : (box36653_11_gram142_run8.bind (run row36653Orientation.signs 8 0xa43040a5438585a4a05454a1a45154a04380a450a150a054a0834051)) = box36653_11_gram142_run16 := by decide +kernel

private def box36653_11_gram142_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram142_run16.bind (run row36653Orientation.signs 6 0xa43040a5438585a4a05454a1))).map Grid.toRows)
private def box36653_11_gram142_run24 : Option (Grid 11) := box36653_11_gram142_run24Rows.map Grid.ofRows
private theorem box36653_11_gram142_run24_eq : (box36653_11_gram142_run16.bind (run row36653Orientation.signs 6 0xa43040a5438585a4a05454a1)) = box36653_11_gram142_run24 := by decide +kernel

private theorem box36653_11_gram142_run : box36653_11_gram140_right.bind (run row36653Orientation.signs 30 0xa43040a5438585a4a05454a1a45154a04380a450a150a054a083405154a0a340a154a054405154a04380a08340515480a385a0524051548053805320) = box36653_11_gram142_run24 :=
  run_from_eq row36653Orientation.signs 8 22 0xa43040a5438585a4a05454a1a45154a04380a450a150a054a083405154a0a340a154a054405154a04380a08340515480a385a0524051548053805320 box36653_11_gram142_run0_eq (run_from_eq row36653Orientation.signs 8 14 0xa43040a5438585a4a05454a1a45154a04380a450a150a054a083405154a0a340a154a054405154a04380a083 box36653_11_gram142_run8_eq (run_from_eq row36653Orientation.signs 8 6 0xa43040a5438585a4a05454a1a45154a04380a450a150a054a0834051 box36653_11_gram142_run16_eq (box36653_11_gram142_run24_eq)))

def box36653_11_gram142 : Tree 11 := .close 30 0xa43040a5438585a4a05454a1a45154a04380a450a150a054a083405154a0a340a154a054405154a04380a08340515480a385a0524051548053805320
private theorem box36653_11_gram142_checked : box36653_11_gram142.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram140_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram142_run (by decide +kernel)

def box36653_11_gram140 : Tree 11 := .split 2 0x53a8a285 0 5 (74612961007904) box36653_11_gram141 box36653_11_gram142
private theorem box36653_11_gram140_checked : box36653_11_gram140.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram128_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram140_run box36653_11_gram140_left_eq box36653_11_gram140_right_eq box36653_11_gram141_checked box36653_11_gram142_checked

def box36653_11_gram128 : Tree 11 := .split 0 0x0 5 8 (-49660330265027) box36653_11_gram129 box36653_11_gram140
private theorem box36653_11_gram128_checked : box36653_11_gram128.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram127_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram128_run box36653_11_gram128_left_eq box36653_11_gram128_right_eq box36653_11_gram129_checked box36653_11_gram140_checked

private def box36653_11_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram127_right.bind (run row36653Orientation.signs 3 0x408343804083))).map Grid.toRows)
private def box36653_11_gram143_run0 : Option (Grid 11) := box36653_11_gram143_run0Rows.map Grid.ofRows
private theorem box36653_11_gram143_run0_eq : (box36653_11_gram127_right.bind (run row36653Orientation.signs 3 0x408343804083)) = box36653_11_gram143_run0 := by decide +kernel

private theorem box36653_11_gram143_run : box36653_11_gram127_right.bind (run row36653Orientation.signs 3 0x408343804083) = box36653_11_gram143_run0 :=
  box36653_11_gram143_run0_eq

private def box36653_11_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram143_run0 0 0 5 8 (-49660330265027) false).map Grid.toRows)
private def box36653_11_gram143_left : Option (Grid 11) := box36653_11_gram143_leftRows.map Grid.ofRows
private theorem box36653_11_gram143_left_eq : splitChild? row36653Orientation.signs box36653_11_gram143_run0 0 0 5 8 (-49660330265027) false = box36653_11_gram143_left := by decide +kernel

private def box36653_11_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram143_run0 0 0 5 8 (-49660330265027) true).map Grid.toRows)
private def box36653_11_gram143_right : Option (Grid 11) := box36653_11_gram143_rightRows.map Grid.ofRows
private theorem box36653_11_gram143_right_eq : splitChild? row36653Orientation.signs box36653_11_gram143_run0 0 0 5 8 (-49660330265027) true = box36653_11_gram143_right := by decide +kernel

private def box36653_11_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram143_left.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_11_gram144_run0 : Option (Grid 11) := box36653_11_gram144_run0Rows.map Grid.ofRows
private theorem box36653_11_gram144_run0_eq : (box36653_11_gram143_left.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_11_gram144_run0 := by decide +kernel

private theorem box36653_11_gram144_run : box36653_11_gram143_left.bind (run row36653Orientation.signs 1 0x53a8) = box36653_11_gram144_run0 :=
  box36653_11_gram144_run0_eq

private def box36653_11_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram144_run0 0 0 0 5 (74612961007904) false).map Grid.toRows)
private def box36653_11_gram144_left : Option (Grid 11) := box36653_11_gram144_leftRows.map Grid.ofRows
private theorem box36653_11_gram144_left_eq : splitChild? row36653Orientation.signs box36653_11_gram144_run0 0 0 0 5 (74612961007904) false = box36653_11_gram144_left := by decide +kernel

private def box36653_11_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram144_run0 0 0 0 5 (74612961007904) true).map Grid.toRows)
private def box36653_11_gram144_right : Option (Grid 11) := box36653_11_gram144_rightRows.map Grid.ofRows
private theorem box36653_11_gram144_right_eq : splitChild? row36653Orientation.signs box36653_11_gram144_run0 0 0 0 5 (74612961007904) true = box36653_11_gram144_right := by decide +kernel

private def box36653_11_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram144_left.bind (run row36653Orientation.signs 2 0x21505320))).map Grid.toRows)
private def box36653_11_gram145_run0 : Option (Grid 11) := box36653_11_gram145_run0Rows.map Grid.ofRows
private theorem box36653_11_gram145_run0_eq : (box36653_11_gram144_left.bind (run row36653Orientation.signs 2 0x21505320)) = box36653_11_gram145_run0 := by decide +kernel

private theorem box36653_11_gram145_run : box36653_11_gram144_left.bind (run row36653Orientation.signs 2 0x21505320) = box36653_11_gram145_run0 :=
  box36653_11_gram145_run0_eq

private def box36653_11_gram145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram145_run0 0 0 0 8 (174423483979417) false).map Grid.toRows)
private def box36653_11_gram145_left : Option (Grid 11) := box36653_11_gram145_leftRows.map Grid.ofRows
private theorem box36653_11_gram145_left_eq : splitChild? row36653Orientation.signs box36653_11_gram145_run0 0 0 0 8 (174423483979417) false = box36653_11_gram145_left := by decide +kernel

private def box36653_11_gram145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram145_run0 0 0 0 8 (174423483979417) true).map Grid.toRows)
private def box36653_11_gram145_right : Option (Grid 11) := box36653_11_gram145_rightRows.map Grid.ofRows
private theorem box36653_11_gram145_right_eq : splitChild? row36653Orientation.signs box36653_11_gram145_run0 0 0 0 8 (174423483979417) true = box36653_11_gram145_right := by decide +kernel

private def box36653_11_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram145_left.bind (run row36653Orientation.signs 2 0x80535380))).map Grid.toRows)
private def box36653_11_gram146_run0 : Option (Grid 11) := box36653_11_gram146_run0Rows.map Grid.ofRows
private theorem box36653_11_gram146_run0_eq : (box36653_11_gram145_left.bind (run row36653Orientation.signs 2 0x80535380)) = box36653_11_gram146_run0 := by decide +kernel

private theorem box36653_11_gram146_run : box36653_11_gram145_left.bind (run row36653Orientation.signs 2 0x80535380) = box36653_11_gram146_run0 :=
  box36653_11_gram146_run0_eq

def box36653_11_gram146 : Tree 11 := .close 2 0x80535380
private theorem box36653_11_gram146_checked : box36653_11_gram146.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram145_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram146_run (by decide +kernel)

private def box36653_11_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram145_right.bind (run row36653Orientation.signs 8 0x853053a8a342438053604210a2856083408343808250))).map Grid.toRows)
private def box36653_11_gram147_run0 : Option (Grid 11) := box36653_11_gram147_run0Rows.map Grid.ofRows
private theorem box36653_11_gram147_run0_eq : (box36653_11_gram145_right.bind (run row36653Orientation.signs 8 0x853053a8a342438053604210a2856083408343808250)) = box36653_11_gram147_run0 := by decide +kernel

private def box36653_11_gram147_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram147_run0.bind (run row36653Orientation.signs 3 0x853053a8a342))).map Grid.toRows)
private def box36653_11_gram147_run8 : Option (Grid 11) := box36653_11_gram147_run8Rows.map Grid.ofRows
private theorem box36653_11_gram147_run8_eq : (box36653_11_gram147_run0.bind (run row36653Orientation.signs 3 0x853053a8a342)) = box36653_11_gram147_run8 := by decide +kernel

private theorem box36653_11_gram147_run : box36653_11_gram145_right.bind (run row36653Orientation.signs 11 0x853053a8a342438053604210a2856083408343808250) = box36653_11_gram147_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x853053a8a342438053604210a2856083408343808250 box36653_11_gram147_run0_eq (box36653_11_gram147_run8_eq)

def box36653_11_gram147 : Tree 11 := .close 11 0x853053a8a342438053604210a2856083408343808250
private theorem box36653_11_gram147_checked : box36653_11_gram147.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram145_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram147_run (by decide +kernel)

def box36653_11_gram145 : Tree 11 := .split 2 0x21505320 0 8 (174423483979417) box36653_11_gram146 box36653_11_gram147
private theorem box36653_11_gram145_checked : box36653_11_gram145.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram144_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram145_run box36653_11_gram145_left_eq box36653_11_gram145_right_eq box36653_11_gram146_checked box36653_11_gram147_checked

private def box36653_11_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram144_right.bind (run row36653Orientation.signs 3 0x815282102150))).map Grid.toRows)
private def box36653_11_gram148_run0 : Option (Grid 11) := box36653_11_gram148_run0Rows.map Grid.ofRows
private theorem box36653_11_gram148_run0_eq : (box36653_11_gram144_right.bind (run row36653Orientation.signs 3 0x815282102150)) = box36653_11_gram148_run0 := by decide +kernel

private theorem box36653_11_gram148_run : box36653_11_gram144_right.bind (run row36653Orientation.signs 3 0x815282102150) = box36653_11_gram148_run0 :=
  box36653_11_gram148_run0_eq

private def box36653_11_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram148_run0 0 0 0 8 (174423483979417) false).map Grid.toRows)
private def box36653_11_gram148_left : Option (Grid 11) := box36653_11_gram148_leftRows.map Grid.ofRows
private theorem box36653_11_gram148_left_eq : splitChild? row36653Orientation.signs box36653_11_gram148_run0 0 0 0 8 (174423483979417) false = box36653_11_gram148_left := by decide +kernel

private def box36653_11_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram148_run0 0 0 0 8 (174423483979417) true).map Grid.toRows)
private def box36653_11_gram148_right : Option (Grid 11) := box36653_11_gram148_rightRows.map Grid.ofRows
private theorem box36653_11_gram148_right_eq : splitChild? row36653Orientation.signs box36653_11_gram148_run0 0 0 0 8 (174423483979417) true = box36653_11_gram148_right := by decide +kernel

private def box36653_11_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram148_left.bind (run row36653Orientation.signs 2 0x53103180))).map Grid.toRows)
private def box36653_11_gram149_run0 : Option (Grid 11) := box36653_11_gram149_run0Rows.map Grid.ofRows
private theorem box36653_11_gram149_run0_eq : (box36653_11_gram148_left.bind (run row36653Orientation.signs 2 0x53103180)) = box36653_11_gram149_run0 := by decide +kernel

private theorem box36653_11_gram149_run : box36653_11_gram148_left.bind (run row36653Orientation.signs 2 0x53103180) = box36653_11_gram149_run0 :=
  box36653_11_gram149_run0_eq

private def box36653_11_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram149_run0 0 0 5 8 (-74612961007905) false).map Grid.toRows)
private def box36653_11_gram149_left : Option (Grid 11) := box36653_11_gram149_leftRows.map Grid.ofRows
private theorem box36653_11_gram149_left_eq : splitChild? row36653Orientation.signs box36653_11_gram149_run0 0 0 5 8 (-74612961007905) false = box36653_11_gram149_left := by decide +kernel

private def box36653_11_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram149_run0 0 0 5 8 (-74612961007905) true).map Grid.toRows)
private def box36653_11_gram149_right : Option (Grid 11) := box36653_11_gram149_rightRows.map Grid.ofRows
private theorem box36653_11_gram149_right_eq : splitChild? row36653Orientation.signs box36653_11_gram149_run0 0 0 5 8 (-74612961007905) true = box36653_11_gram149_right := by decide +kernel

private def box36653_11_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram149_left.bind (run row36653Orientation.signs 6 0x53a8a385853053a8a3855380))).map Grid.toRows)
private def box36653_11_gram150_run0 : Option (Grid 11) := box36653_11_gram150_run0Rows.map Grid.ofRows
private theorem box36653_11_gram150_run0_eq : (box36653_11_gram149_left.bind (run row36653Orientation.signs 6 0x53a8a385853053a8a3855380)) = box36653_11_gram150_run0 := by decide +kernel

private theorem box36653_11_gram150_run : box36653_11_gram149_left.bind (run row36653Orientation.signs 6 0x53a8a385853053a8a3855380) = box36653_11_gram150_run0 :=
  box36653_11_gram150_run0_eq

def box36653_11_gram150 : Tree 11 := .close 6 0x53a8a385853053a8a3855380
private theorem box36653_11_gram150_checked : box36653_11_gram150.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram149_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram150_run (by decide +kernel)

private def box36653_11_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram149_right.bind (run row36653Orientation.signs 3 0x53a8a3855380))).map Grid.toRows)
private def box36653_11_gram151_run0 : Option (Grid 11) := box36653_11_gram151_run0Rows.map Grid.ofRows
private theorem box36653_11_gram151_run0_eq : (box36653_11_gram149_right.bind (run row36653Orientation.signs 3 0x53a8a3855380)) = box36653_11_gram151_run0 := by decide +kernel

private theorem box36653_11_gram151_run : box36653_11_gram149_right.bind (run row36653Orientation.signs 3 0x53a8a3855380) = box36653_11_gram151_run0 :=
  box36653_11_gram151_run0_eq

def box36653_11_gram151 : Tree 11 := .close 3 0x53a8a3855380
private theorem box36653_11_gram151_checked : box36653_11_gram151.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram149_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram151_run (by decide +kernel)

def box36653_11_gram149 : Tree 11 := .split 2 0x53103180 5 8 (-74612961007905) box36653_11_gram150 box36653_11_gram151
private theorem box36653_11_gram149_checked : box36653_11_gram149.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram148_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram149_run box36653_11_gram149_left_eq box36653_11_gram149_right_eq box36653_11_gram150_checked box36653_11_gram151_checked

private def box36653_11_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram148_right.bind (run row36653Orientation.signs 8 0x83a5a38553a4a354543153603150853053a86052a34243803180653053a84286a2854083a342438053605310821042104286a2856083408365828152438031808210))).map Grid.toRows)
private def box36653_11_gram152_run0 : Option (Grid 11) := box36653_11_gram152_run0Rows.map Grid.ofRows
private theorem box36653_11_gram152_run0_eq : (box36653_11_gram148_right.bind (run row36653Orientation.signs 8 0x83a5a38553a4a354543153603150853053a86052a34243803180653053a84286a2854083a342438053605310821042104286a2856083408365828152438031808210)) = box36653_11_gram152_run0 := by decide +kernel

private def box36653_11_gram152_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram152_run0.bind (run row36653Orientation.signs 8 0x83a5a38553a4a354543153603150853053a86052a34243803180653053a84286a2854083a342438053605310821042104286))).map Grid.toRows)
private def box36653_11_gram152_run8 : Option (Grid 11) := box36653_11_gram152_run8Rows.map Grid.ofRows
private theorem box36653_11_gram152_run8_eq : (box36653_11_gram152_run0.bind (run row36653Orientation.signs 8 0x83a5a38553a4a354543153603150853053a86052a34243803180653053a84286a2854083a342438053605310821042104286)) = box36653_11_gram152_run8 := by decide +kernel

private def box36653_11_gram152_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram152_run8.bind (run row36653Orientation.signs 8 0x83a5a38553a4a354543153603150853053a86052a34243803180653053a84286a285))).map Grid.toRows)
private def box36653_11_gram152_run16 : Option (Grid 11) := box36653_11_gram152_run16Rows.map Grid.ofRows
private theorem box36653_11_gram152_run16_eq : (box36653_11_gram152_run8.bind (run row36653Orientation.signs 8 0x83a5a38553a4a354543153603150853053a86052a34243803180653053a84286a285)) = box36653_11_gram152_run16 := by decide +kernel

private def box36653_11_gram152_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram152_run16.bind (run row36653Orientation.signs 8 0x83a5a38553a4a354543153603150853053a8))).map Grid.toRows)
private def box36653_11_gram152_run24 : Option (Grid 11) := box36653_11_gram152_run24Rows.map Grid.ofRows
private theorem box36653_11_gram152_run24_eq : (box36653_11_gram152_run16.bind (run row36653Orientation.signs 8 0x83a5a38553a4a354543153603150853053a8)) = box36653_11_gram152_run24 := by decide +kernel

private def box36653_11_gram152_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram152_run24.bind (run row36653Orientation.signs 1 0x83a5))).map Grid.toRows)
private def box36653_11_gram152_run32 : Option (Grid 11) := box36653_11_gram152_run32Rows.map Grid.ofRows
private theorem box36653_11_gram152_run32_eq : (box36653_11_gram152_run24.bind (run row36653Orientation.signs 1 0x83a5)) = box36653_11_gram152_run32 := by decide +kernel

private theorem box36653_11_gram152_run : box36653_11_gram148_right.bind (run row36653Orientation.signs 33 0x83a5a38553a4a354543153603150853053a86052a34243803180653053a84286a2854083a342438053605310821042104286a2856083408365828152438031808210) = box36653_11_gram152_run32 :=
  run_from_eq row36653Orientation.signs 8 25 0x83a5a38553a4a354543153603150853053a86052a34243803180653053a84286a2854083a342438053605310821042104286a2856083408365828152438031808210 box36653_11_gram152_run0_eq (run_from_eq row36653Orientation.signs 8 17 0x83a5a38553a4a354543153603150853053a86052a34243803180653053a84286a2854083a342438053605310821042104286 box36653_11_gram152_run8_eq (run_from_eq row36653Orientation.signs 8 9 0x83a5a38553a4a354543153603150853053a86052a34243803180653053a84286a285 box36653_11_gram152_run16_eq (run_from_eq row36653Orientation.signs 8 1 0x83a5a38553a4a354543153603150853053a8 box36653_11_gram152_run24_eq (box36653_11_gram152_run32_eq))))

def box36653_11_gram152 : Tree 11 := .close 33 0x83a5a38553a4a354543153603150853053a86052a34243803180653053a84286a2854083a342438053605310821042104286a2856083408365828152438031808210
private theorem box36653_11_gram152_checked : box36653_11_gram152.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram148_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram152_run (by decide +kernel)

def box36653_11_gram148 : Tree 11 := .split 3 0x815282102150 0 8 (174423483979417) box36653_11_gram149 box36653_11_gram152
private theorem box36653_11_gram148_checked : box36653_11_gram148.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram144_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram148_run box36653_11_gram148_left_eq box36653_11_gram148_right_eq box36653_11_gram149_checked box36653_11_gram152_checked

def box36653_11_gram144 : Tree 11 := .split 1 0x53a8 0 5 (74612961007904) box36653_11_gram145 box36653_11_gram148
private theorem box36653_11_gram144_checked : box36653_11_gram144.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram143_left = true :=
  Tree.checkToFrom_split_eq box36653_11_gram144_run box36653_11_gram144_left_eq box36653_11_gram144_right_eq box36653_11_gram145_checked box36653_11_gram148_checked

private def box36653_11_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram143_right.bind (run row36653Orientation.signs 4 0x318053a881528250))).map Grid.toRows)
private def box36653_11_gram153_run0 : Option (Grid 11) := box36653_11_gram153_run0Rows.map Grid.ofRows
private theorem box36653_11_gram153_run0_eq : (box36653_11_gram143_right.bind (run row36653Orientation.signs 4 0x318053a881528250)) = box36653_11_gram153_run0 := by decide +kernel

private theorem box36653_11_gram153_run : box36653_11_gram143_right.bind (run row36653Orientation.signs 4 0x318053a881528250) = box36653_11_gram153_run0 :=
  box36653_11_gram153_run0_eq

private def box36653_11_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram153_run0 0 0 0 5 (74612961007904) false).map Grid.toRows)
private def box36653_11_gram153_left : Option (Grid 11) := box36653_11_gram153_leftRows.map Grid.ofRows
private theorem box36653_11_gram153_left_eq : splitChild? row36653Orientation.signs box36653_11_gram153_run0 0 0 0 5 (74612961007904) false = box36653_11_gram153_left := by decide +kernel

private def box36653_11_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram153_run0 0 0 0 5 (74612961007904) true).map Grid.toRows)
private def box36653_11_gram153_right : Option (Grid 11) := box36653_11_gram153_rightRows.map Grid.ofRows
private theorem box36653_11_gram153_right_eq : splitChild? row36653Orientation.signs box36653_11_gram153_run0 0 0 0 5 (74612961007904) true = box36653_11_gram153_right := by decide +kernel

private def box36653_11_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram153_left.bind (run row36653Orientation.signs 4 0x8530805353805310))).map Grid.toRows)
private def box36653_11_gram154_run0 : Option (Grid 11) := box36653_11_gram154_run0Rows.map Grid.ofRows
private theorem box36653_11_gram154_run0_eq : (box36653_11_gram153_left.bind (run row36653Orientation.signs 4 0x8530805353805310)) = box36653_11_gram154_run0 := by decide +kernel

private theorem box36653_11_gram154_run : box36653_11_gram153_left.bind (run row36653Orientation.signs 4 0x8530805353805310) = box36653_11_gram154_run0 :=
  box36653_11_gram154_run0_eq

def box36653_11_gram154 : Tree 11 := .close 4 0x8530805353805310
private theorem box36653_11_gram154_checked : box36653_11_gram154.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram153_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram154_run (by decide +kernel)

private def box36653_11_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram153_right.bind (run row36653Orientation.signs 6 0xa052a2858152825021505310))).map Grid.toRows)
private def box36653_11_gram155_run0 : Option (Grid 11) := box36653_11_gram155_run0Rows.map Grid.ofRows
private theorem box36653_11_gram155_run0_eq : (box36653_11_gram153_right.bind (run row36653Orientation.signs 6 0xa052a2858152825021505310)) = box36653_11_gram155_run0 := by decide +kernel

private theorem box36653_11_gram155_run : box36653_11_gram153_right.bind (run row36653Orientation.signs 6 0xa052a2858152825021505310) = box36653_11_gram155_run0 :=
  box36653_11_gram155_run0_eq

private def box36653_11_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram155_run0 0 0 0 8 (174423483979417) false).map Grid.toRows)
private def box36653_11_gram155_left : Option (Grid 11) := box36653_11_gram155_leftRows.map Grid.ofRows
private theorem box36653_11_gram155_left_eq : splitChild? row36653Orientation.signs box36653_11_gram155_run0 0 0 0 8 (174423483979417) false = box36653_11_gram155_left := by decide +kernel

private def box36653_11_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_11_gram155_run0 0 0 0 8 (174423483979417) true).map Grid.toRows)
private def box36653_11_gram155_right : Option (Grid 11) := box36653_11_gram155_rightRows.map Grid.ofRows
private theorem box36653_11_gram155_right_eq : splitChild? row36653Orientation.signs box36653_11_gram155_run0 0 0 0 8 (174423483979417) true = box36653_11_gram155_right := by decide +kernel

private def box36653_11_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram155_left.bind (run row36653Orientation.signs 8 0x50a44083a0434051504154a04380a4505410a054a08340834051548043805410a38540834051548053804380))).map Grid.toRows)
private def box36653_11_gram156_run0 : Option (Grid 11) := box36653_11_gram156_run0Rows.map Grid.ofRows
private theorem box36653_11_gram156_run0_eq : (box36653_11_gram155_left.bind (run row36653Orientation.signs 8 0x50a44083a0434051504154a04380a4505410a054a08340834051548043805410a38540834051548053804380)) = box36653_11_gram156_run0 := by decide +kernel

private def box36653_11_gram156_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram156_run0.bind (run row36653Orientation.signs 8 0x50a44083a0434051504154a04380a4505410a054a083408340515480))).map Grid.toRows)
private def box36653_11_gram156_run8 : Option (Grid 11) := box36653_11_gram156_run8Rows.map Grid.ofRows
private theorem box36653_11_gram156_run8_eq : (box36653_11_gram156_run0.bind (run row36653Orientation.signs 8 0x50a44083a0434051504154a04380a4505410a054a083408340515480)) = box36653_11_gram156_run8 := by decide +kernel

private def box36653_11_gram156_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram156_run8.bind (run row36653Orientation.signs 6 0x50a44083a0434051504154a0))).map Grid.toRows)
private def box36653_11_gram156_run16 : Option (Grid 11) := box36653_11_gram156_run16Rows.map Grid.ofRows
private theorem box36653_11_gram156_run16_eq : (box36653_11_gram156_run8.bind (run row36653Orientation.signs 6 0x50a44083a0434051504154a0)) = box36653_11_gram156_run16 := by decide +kernel

private theorem box36653_11_gram156_run : box36653_11_gram155_left.bind (run row36653Orientation.signs 22 0x50a44083a0434051504154a04380a4505410a054a08340834051548043805410a38540834051548053804380) = box36653_11_gram156_run16 :=
  run_from_eq row36653Orientation.signs 8 14 0x50a44083a0434051504154a04380a4505410a054a08340834051548043805410a38540834051548053804380 box36653_11_gram156_run0_eq (run_from_eq row36653Orientation.signs 8 6 0x50a44083a0434051504154a04380a4505410a054a083408340515480 box36653_11_gram156_run8_eq (box36653_11_gram156_run16_eq))

def box36653_11_gram156 : Tree 11 := .close 22 0x50a44083a0434051504154a04380a4505410a054a08340834051548043805410a38540834051548053804380
private theorem box36653_11_gram156_checked : box36653_11_gram156.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram155_left = true :=
  Tree.checkToFrom_close_eq box36653_11_gram156_run (by decide +kernel)

private def box36653_11_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram155_right.bind (run row36653Orientation.signs 8 0x853053a4a354541043854085541040854083405154104385408354824382541042103210428631844083815243808210a3854083408153808150))).map Grid.toRows)
private def box36653_11_gram157_run0 : Option (Grid 11) := box36653_11_gram157_run0Rows.map Grid.ofRows
private theorem box36653_11_gram157_run0_eq : (box36653_11_gram155_right.bind (run row36653Orientation.signs 8 0x853053a4a354541043854085541040854083405154104385408354824382541042103210428631844083815243808210a3854083408153808150)) = box36653_11_gram157_run0 := by decide +kernel

private def box36653_11_gram157_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram157_run0.bind (run row36653Orientation.signs 8 0x853053a4a354541043854085541040854083405154104385408354824382541042103210428631844083))).map Grid.toRows)
private def box36653_11_gram157_run8 : Option (Grid 11) := box36653_11_gram157_run8Rows.map Grid.ofRows
private theorem box36653_11_gram157_run8_eq : (box36653_11_gram157_run0.bind (run row36653Orientation.signs 8 0x853053a4a354541043854085541040854083405154104385408354824382541042103210428631844083)) = box36653_11_gram157_run8 := by decide +kernel

private def box36653_11_gram157_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram157_run8.bind (run row36653Orientation.signs 8 0x853053a4a3545410438540855410408540834051541043854083))).map Grid.toRows)
private def box36653_11_gram157_run16 : Option (Grid 11) := box36653_11_gram157_run16Rows.map Grid.ofRows
private theorem box36653_11_gram157_run16_eq : (box36653_11_gram157_run8.bind (run row36653Orientation.signs 8 0x853053a4a3545410438540855410408540834051541043854083)) = box36653_11_gram157_run16 := by decide +kernel

private def box36653_11_gram157_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_11_gram157_run16.bind (run row36653Orientation.signs 5 0x853053a4a35454104385))).map Grid.toRows)
private def box36653_11_gram157_run24 : Option (Grid 11) := box36653_11_gram157_run24Rows.map Grid.ofRows
private theorem box36653_11_gram157_run24_eq : (box36653_11_gram157_run16.bind (run row36653Orientation.signs 5 0x853053a4a35454104385)) = box36653_11_gram157_run24 := by decide +kernel

private theorem box36653_11_gram157_run : box36653_11_gram155_right.bind (run row36653Orientation.signs 29 0x853053a4a354541043854085541040854083405154104385408354824382541042103210428631844083815243808210a3854083408153808150) = box36653_11_gram157_run24 :=
  run_from_eq row36653Orientation.signs 8 21 0x853053a4a354541043854085541040854083405154104385408354824382541042103210428631844083815243808210a3854083408153808150 box36653_11_gram157_run0_eq (run_from_eq row36653Orientation.signs 8 13 0x853053a4a354541043854085541040854083405154104385408354824382541042103210428631844083 box36653_11_gram157_run8_eq (run_from_eq row36653Orientation.signs 8 5 0x853053a4a3545410438540855410408540834051541043854083 box36653_11_gram157_run16_eq (box36653_11_gram157_run24_eq)))

def box36653_11_gram157 : Tree 11 := .close 29 0x853053a4a354541043854085541040854083405154104385408354824382541042103210428631844083815243808210a3854083408153808150
private theorem box36653_11_gram157_checked : box36653_11_gram157.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram155_right = true :=
  Tree.checkToFrom_close_eq box36653_11_gram157_run (by decide +kernel)

def box36653_11_gram155 : Tree 11 := .split 6 0xa052a2858152825021505310 0 8 (174423483979417) box36653_11_gram156 box36653_11_gram157
private theorem box36653_11_gram155_checked : box36653_11_gram155.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram153_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram155_run box36653_11_gram155_left_eq box36653_11_gram155_right_eq box36653_11_gram156_checked box36653_11_gram157_checked

def box36653_11_gram153 : Tree 11 := .split 4 0x318053a881528250 0 5 (74612961007904) box36653_11_gram154 box36653_11_gram155
private theorem box36653_11_gram153_checked : box36653_11_gram153.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram143_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram153_run box36653_11_gram153_left_eq box36653_11_gram153_right_eq box36653_11_gram154_checked box36653_11_gram155_checked

def box36653_11_gram143 : Tree 11 := .split 3 0x408343804083 5 8 (-49660330265027) box36653_11_gram144 box36653_11_gram153
private theorem box36653_11_gram143_checked : box36653_11_gram143.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram127_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram143_run box36653_11_gram143_left_eq box36653_11_gram143_right_eq box36653_11_gram144_checked box36653_11_gram153_checked

def box36653_11_gram127 : Tree 11 := .split 2 0x40512150 0 8 (149470853236539) box36653_11_gram128 box36653_11_gram143
private theorem box36653_11_gram127_checked : box36653_11_gram127.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram119_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram127_run box36653_11_gram127_left_eq box36653_11_gram127_right_eq box36653_11_gram128_checked box36653_11_gram143_checked

def box36653_11_gram119 : Tree 11 := .split 0 0x0 0 5 (49660330265026) box36653_11_gram120 box36653_11_gram127
private theorem box36653_11_gram119_checked : box36653_11_gram119.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram59_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram119_run box36653_11_gram119_left_eq box36653_11_gram119_right_eq box36653_11_gram120_checked box36653_11_gram127_checked

def box36653_11_gram59 : Tree 11 := .split 0 0x0 5 8 (-99565591750783) box36653_11_gram60 box36653_11_gram119
theorem box36653_11_gram59_checked : box36653_11_gram59.checkToFrom row36653Orientation.signs (fun _ => false) box36653_11_gram1_right = true :=
  Tree.checkToFrom_split_eq box36653_11_gram59_run box36653_11_gram59_left_eq box36653_11_gram59_right_eq box36653_11_gram60_checked box36653_11_gram119_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
