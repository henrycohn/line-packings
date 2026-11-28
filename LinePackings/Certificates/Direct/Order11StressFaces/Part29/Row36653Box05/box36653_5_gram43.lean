module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box05.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box05.Bounds

/-! # Gram checks for row 36653 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_5_gram43_run : box36653_5_gram1_right.bind (run row36653Orientation.signs 0 0x0) = box36653_5_gram1_right :=
  run_from_zero row36653Orientation.signs 0 box36653_5_gram1_right

private def box36653_5_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram1_right 0 0 5 8 (-94653691289030) false).map Grid.toRows)
private def box36653_5_gram43_left : Option (Grid 11) := box36653_5_gram43_leftRows.map Grid.ofRows
private theorem box36653_5_gram43_left_eq : splitChild? row36653Orientation.signs box36653_5_gram1_right 0 0 5 8 (-94653691289030) false = box36653_5_gram43_left := by decide +kernel

private def box36653_5_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram1_right 0 0 5 8 (-94653691289030) true).map Grid.toRows)
private def box36653_5_gram43_right : Option (Grid 11) := box36653_5_gram43_rightRows.map Grid.ofRows
private theorem box36653_5_gram43_right_eq : splitChild? row36653Orientation.signs box36653_5_gram1_right 0 0 5 8 (-94653691289030) true = box36653_5_gram43_right := by decide +kernel

private theorem box36653_5_gram44_run : box36653_5_gram43_left.bind (run row36653Orientation.signs 0 0x0) = box36653_5_gram43_left :=
  run_from_zero row36653Orientation.signs 0 box36653_5_gram43_left

private def box36653_5_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram43_left 0 0 0 5 (43582074770383) false).map Grid.toRows)
private def box36653_5_gram44_left : Option (Grid 11) := box36653_5_gram44_leftRows.map Grid.ofRows
private theorem box36653_5_gram44_left_eq : splitChild? row36653Orientation.signs box36653_5_gram43_left 0 0 0 5 (43582074770383) false = box36653_5_gram44_left := by decide +kernel

private def box36653_5_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram43_left 0 0 0 5 (43582074770383) true).map Grid.toRows)
private def box36653_5_gram44_right : Option (Grid 11) := box36653_5_gram44_rightRows.map Grid.ofRows
private theorem box36653_5_gram44_right_eq : splitChild? row36653Orientation.signs box36653_5_gram43_left 0 0 0 5 (43582074770383) true = box36653_5_gram44_right := by decide +kernel

private def box36653_5_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram44_left.bind (run row36653Orientation.signs 5 0x42515021215050212150))).map Grid.toRows)
private def box36653_5_gram45_run0 : Option (Grid 11) := box36653_5_gram45_run0Rows.map Grid.ofRows
private theorem box36653_5_gram45_run0_eq : (box36653_5_gram44_left.bind (run row36653Orientation.signs 5 0x42515021215050212150)) = box36653_5_gram45_run0 := by decide +kernel

private theorem box36653_5_gram45_run : box36653_5_gram44_left.bind (run row36653Orientation.signs 5 0x42515021215050212150) = box36653_5_gram45_run0 :=
  box36653_5_gram45_run0_eq

private def box36653_5_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram45_run0 0 0 0 8 (145725307807677) false).map Grid.toRows)
private def box36653_5_gram45_left : Option (Grid 11) := box36653_5_gram45_leftRows.map Grid.ofRows
private theorem box36653_5_gram45_left_eq : splitChild? row36653Orientation.signs box36653_5_gram45_run0 0 0 0 8 (145725307807677) false = box36653_5_gram45_left := by decide +kernel

private def box36653_5_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram45_run0 0 0 0 8 (145725307807677) true).map Grid.toRows)
private def box36653_5_gram45_right : Option (Grid 11) := box36653_5_gram45_rightRows.map Grid.ofRows
private theorem box36653_5_gram45_right_eq : splitChild? row36653Orientation.signs box36653_5_gram45_run0 0 0 0 8 (145725307807677) true = box36653_5_gram45_right := by decide +kernel

private def box36653_5_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram45_left.bind (run row36653Orientation.signs 5 0x5310a083318081508210))).map Grid.toRows)
private def box36653_5_gram46_run0 : Option (Grid 11) := box36653_5_gram46_run0Rows.map Grid.ofRows
private theorem box36653_5_gram46_run0_eq : (box36653_5_gram45_left.bind (run row36653Orientation.signs 5 0x5310a083318081508210)) = box36653_5_gram46_run0 := by decide +kernel

private theorem box36653_5_gram46_run : box36653_5_gram45_left.bind (run row36653Orientation.signs 5 0x5310a083318081508210) = box36653_5_gram46_run0 :=
  box36653_5_gram46_run0_eq

private def box36653_5_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram46_run0 0 0 5 8 (-145725307807677) false).map Grid.toRows)
private def box36653_5_gram46_left : Option (Grid 11) := box36653_5_gram46_leftRows.map Grid.ofRows
private theorem box36653_5_gram46_left_eq : splitChild? row36653Orientation.signs box36653_5_gram46_run0 0 0 5 8 (-145725307807677) false = box36653_5_gram46_left := by decide +kernel

private def box36653_5_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram46_run0 0 0 5 8 (-145725307807677) true).map Grid.toRows)
private def box36653_5_gram46_right : Option (Grid 11) := box36653_5_gram46_rightRows.map Grid.ofRows
private theorem box36653_5_gram46_right_eq : splitChild? row36653Orientation.signs box36653_5_gram46_run0 0 0 5 8 (-145725307807677) true = box36653_5_gram46_right := by decide +kernel

private def box36653_5_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram46_left.bind (run row36653Orientation.signs 8 0xa054a083a052a3424380421040a5a285a052321054a882a5a28531808150))).map Grid.toRows)
private def box36653_5_gram47_run0 : Option (Grid 11) := box36653_5_gram47_run0Rows.map Grid.ofRows
private theorem box36653_5_gram47_run0_eq : (box36653_5_gram46_left.bind (run row36653Orientation.signs 8 0xa054a083a052a3424380421040a5a285a052321054a882a5a28531808150)) = box36653_5_gram47_run0 := by decide +kernel

private def box36653_5_gram47_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram47_run0.bind (run row36653Orientation.signs 7 0xa054a083a052a3424380421040a5))).map Grid.toRows)
private def box36653_5_gram47_run8 : Option (Grid 11) := box36653_5_gram47_run8Rows.map Grid.ofRows
private theorem box36653_5_gram47_run8_eq : (box36653_5_gram47_run0.bind (run row36653Orientation.signs 7 0xa054a083a052a3424380421040a5)) = box36653_5_gram47_run8 := by decide +kernel

private theorem box36653_5_gram47_run : box36653_5_gram46_left.bind (run row36653Orientation.signs 15 0xa054a083a052a3424380421040a5a285a052321054a882a5a28531808150) = box36653_5_gram47_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0xa054a083a052a3424380421040a5a285a052321054a882a5a28531808150 box36653_5_gram47_run0_eq (box36653_5_gram47_run8_eq)

def box36653_5_gram47 : Tree 11 := .close 15 0xa054a083a052a3424380421040a5a285a052321054a882a5a28531808150
private theorem box36653_5_gram47_checked : box36653_5_gram47.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram46_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram47_run (by decide +kernel)

private def box36653_5_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram46_right.bind (run row36653Orientation.signs 3 0x853053a85380))).map Grid.toRows)
private def box36653_5_gram48_run0 : Option (Grid 11) := box36653_5_gram48_run0Rows.map Grid.ofRows
private theorem box36653_5_gram48_run0_eq : (box36653_5_gram46_right.bind (run row36653Orientation.signs 3 0x853053a85380)) = box36653_5_gram48_run0 := by decide +kernel

private theorem box36653_5_gram48_run : box36653_5_gram46_right.bind (run row36653Orientation.signs 3 0x853053a85380) = box36653_5_gram48_run0 :=
  box36653_5_gram48_run0_eq

def box36653_5_gram48 : Tree 11 := .close 3 0x853053a85380
private theorem box36653_5_gram48_checked : box36653_5_gram48.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram46_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram48_run (by decide +kernel)

def box36653_5_gram46 : Tree 11 := .split 5 0x5310a083318081508210 5 8 (-145725307807677) box36653_5_gram47 box36653_5_gram48
private theorem box36653_5_gram46_checked : box36653_5_gram46.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram45_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram46_run box36653_5_gram46_left_eq box36653_5_gram46_right_eq box36653_5_gram47_checked box36653_5_gram48_checked

private def box36653_5_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram45_right.bind (run row36653Orientation.signs 8 0x43804210408343805360652053108210321060834083318081508130))).map Grid.toRows)
private def box36653_5_gram49_run0 : Option (Grid 11) := box36653_5_gram49_run0Rows.map Grid.ofRows
private theorem box36653_5_gram49_run0_eq : (box36653_5_gram45_right.bind (run row36653Orientation.signs 8 0x43804210408343805360652053108210321060834083318081508130)) = box36653_5_gram49_run0 := by decide +kernel

private def box36653_5_gram49_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram49_run0.bind (run row36653Orientation.signs 6 0x438042104083438053606520))).map Grid.toRows)
private def box36653_5_gram49_run8 : Option (Grid 11) := box36653_5_gram49_run8Rows.map Grid.ofRows
private theorem box36653_5_gram49_run8_eq : (box36653_5_gram49_run0.bind (run row36653Orientation.signs 6 0x438042104083438053606520)) = box36653_5_gram49_run8 := by decide +kernel

private theorem box36653_5_gram49_run : box36653_5_gram45_right.bind (run row36653Orientation.signs 14 0x43804210408343805360652053108210321060834083318081508130) = box36653_5_gram49_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x43804210408343805360652053108210321060834083318081508130 box36653_5_gram49_run0_eq (box36653_5_gram49_run8_eq)

private def box36653_5_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram49_run8 0 0 5 8 (-145725307807677) false).map Grid.toRows)
private def box36653_5_gram49_left : Option (Grid 11) := box36653_5_gram49_leftRows.map Grid.ofRows
private theorem box36653_5_gram49_left_eq : splitChild? row36653Orientation.signs box36653_5_gram49_run8 0 0 5 8 (-145725307807677) false = box36653_5_gram49_left := by decide +kernel

private def box36653_5_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram49_run8 0 0 5 8 (-145725307807677) true).map Grid.toRows)
private def box36653_5_gram49_right : Option (Grid 11) := box36653_5_gram49_rightRows.map Grid.ofRows
private theorem box36653_5_gram49_right_eq : splitChild? row36653Orientation.signs box36653_5_gram49_run8 0 0 5 8 (-145725307807677) true = box36653_5_gram49_right := by decide +kernel

private def box36653_5_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram49_left.bind (run row36653Orientation.signs 8 0x6350653053a860a8a054a083a052a34243804210a685a28542514051321054a882a531808150))).map Grid.toRows)
private def box36653_5_gram50_run0 : Option (Grid 11) := box36653_5_gram50_run0Rows.map Grid.ofRows
private theorem box36653_5_gram50_run0_eq : (box36653_5_gram49_left.bind (run row36653Orientation.signs 8 0x6350653053a860a8a054a083a052a34243804210a685a28542514051321054a882a531808150)) = box36653_5_gram50_run0 := by decide +kernel

private def box36653_5_gram50_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram50_run0.bind (run row36653Orientation.signs 8 0x6350653053a860a8a054a083a052a34243804210a685))).map Grid.toRows)
private def box36653_5_gram50_run8 : Option (Grid 11) := box36653_5_gram50_run8Rows.map Grid.ofRows
private theorem box36653_5_gram50_run8_eq : (box36653_5_gram50_run0.bind (run row36653Orientation.signs 8 0x6350653053a860a8a054a083a052a34243804210a685)) = box36653_5_gram50_run8 := by decide +kernel

private def box36653_5_gram50_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram50_run8.bind (run row36653Orientation.signs 3 0x6350653053a8))).map Grid.toRows)
private def box36653_5_gram50_run16 : Option (Grid 11) := box36653_5_gram50_run16Rows.map Grid.ofRows
private theorem box36653_5_gram50_run16_eq : (box36653_5_gram50_run8.bind (run row36653Orientation.signs 3 0x6350653053a8)) = box36653_5_gram50_run16 := by decide +kernel

private theorem box36653_5_gram50_run : box36653_5_gram49_left.bind (run row36653Orientation.signs 19 0x6350653053a860a8a054a083a052a34243804210a685a28542514051321054a882a531808150) = box36653_5_gram50_run16 :=
  run_from_eq row36653Orientation.signs 8 11 0x6350653053a860a8a054a083a052a34243804210a685a28542514051321054a882a531808150 box36653_5_gram50_run0_eq (run_from_eq row36653Orientation.signs 8 3 0x6350653053a860a8a054a083a052a34243804210a685 box36653_5_gram50_run8_eq (box36653_5_gram50_run16_eq))

def box36653_5_gram50 : Tree 11 := .close 19 0x6350653053a860a8a054a083a052a34243804210a685a28542514051321054a882a531808150
private theorem box36653_5_gram50_checked : box36653_5_gram50.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram49_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram50_run (by decide +kernel)

private def box36653_5_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram49_right.bind (run row36653Orientation.signs 8 0x653053a860536052a3428530653053a8a2858250))).map Grid.toRows)
private def box36653_5_gram51_run0 : Option (Grid 11) := box36653_5_gram51_run0Rows.map Grid.ofRows
private theorem box36653_5_gram51_run0_eq : (box36653_5_gram49_right.bind (run row36653Orientation.signs 8 0x653053a860536052a3428530653053a8a2858250)) = box36653_5_gram51_run0 := by decide +kernel

private def box36653_5_gram51_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram51_run0.bind (run row36653Orientation.signs 2 0x653053a8))).map Grid.toRows)
private def box36653_5_gram51_run8 : Option (Grid 11) := box36653_5_gram51_run8Rows.map Grid.ofRows
private theorem box36653_5_gram51_run8_eq : (box36653_5_gram51_run0.bind (run row36653Orientation.signs 2 0x653053a8)) = box36653_5_gram51_run8 := by decide +kernel

private theorem box36653_5_gram51_run : box36653_5_gram49_right.bind (run row36653Orientation.signs 10 0x653053a860536052a3428530653053a8a2858250) = box36653_5_gram51_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x653053a860536052a3428530653053a8a2858250 box36653_5_gram51_run0_eq (box36653_5_gram51_run8_eq)

def box36653_5_gram51 : Tree 11 := .close 10 0x653053a860536052a3428530653053a8a2858250
private theorem box36653_5_gram51_checked : box36653_5_gram51.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram49_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram51_run (by decide +kernel)

def box36653_5_gram49 : Tree 11 := .split 14 0x43804210408343805360652053108210321060834083318081508130 5 8 (-145725307807677) box36653_5_gram50 box36653_5_gram51
private theorem box36653_5_gram49_checked : box36653_5_gram49.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram45_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram49_run box36653_5_gram49_left_eq box36653_5_gram49_right_eq box36653_5_gram50_checked box36653_5_gram51_checked

def box36653_5_gram45 : Tree 11 := .split 5 0x42515021215050212150 0 8 (145725307807677) box36653_5_gram46 box36653_5_gram49
private theorem box36653_5_gram45_checked : box36653_5_gram45.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram44_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram45_run box36653_5_gram45_left_eq box36653_5_gram45_right_eq box36653_5_gram46_checked box36653_5_gram49_checked

private def box36653_5_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram44_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_5_gram52_run0 : Option (Grid 11) := box36653_5_gram52_run0Rows.map Grid.ofRows
private theorem box36653_5_gram52_run0_eq : (box36653_5_gram44_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_5_gram52_run0 := by decide +kernel

private theorem box36653_5_gram52_run : box36653_5_gram44_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_5_gram52_run0 :=
  box36653_5_gram52_run0_eq

private def box36653_5_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram52_run0 0 0 0 8 (145725307807677) false).map Grid.toRows)
private def box36653_5_gram52_left : Option (Grid 11) := box36653_5_gram52_leftRows.map Grid.ofRows
private theorem box36653_5_gram52_left_eq : splitChild? row36653Orientation.signs box36653_5_gram52_run0 0 0 0 8 (145725307807677) false = box36653_5_gram52_left := by decide +kernel

private def box36653_5_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram52_run0 0 0 0 8 (145725307807677) true).map Grid.toRows)
private def box36653_5_gram52_right : Option (Grid 11) := box36653_5_gram52_rightRows.map Grid.ofRows
private theorem box36653_5_gram52_right_eq : splitChild? row36653Orientation.signs box36653_5_gram52_run0 0 0 0 8 (145725307807677) true = box36653_5_gram52_right := by decide +kernel

private theorem box36653_5_gram53_run : box36653_5_gram52_left.bind (run row36653Orientation.signs 0 0x0) = box36653_5_gram52_left :=
  run_from_zero row36653Orientation.signs 0 box36653_5_gram52_left

private def box36653_5_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram52_left 0 0 5 8 (-145725307807677) false).map Grid.toRows)
private def box36653_5_gram53_left : Option (Grid 11) := box36653_5_gram53_leftRows.map Grid.ofRows
private theorem box36653_5_gram53_left_eq : splitChild? row36653Orientation.signs box36653_5_gram52_left 0 0 5 8 (-145725307807677) false = box36653_5_gram53_left := by decide +kernel

private def box36653_5_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram52_left 0 0 5 8 (-145725307807677) true).map Grid.toRows)
private def box36653_5_gram53_right : Option (Grid 11) := box36653_5_gram53_rightRows.map Grid.ofRows
private theorem box36653_5_gram53_right_eq : splitChild? row36653Orientation.signs box36653_5_gram52_left 0 0 5 8 (-145725307807677) true = box36653_5_gram53_right := by decide +kernel

private def box36653_5_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram53_left.bind (run row36653Orientation.signs 5 0xa154605265a854a882a5))).map Grid.toRows)
private def box36653_5_gram54_run0 : Option (Grid 11) := box36653_5_gram54_run0Rows.map Grid.ofRows
private theorem box36653_5_gram54_run0_eq : (box36653_5_gram53_left.bind (run row36653Orientation.signs 5 0xa154605265a854a882a5)) = box36653_5_gram54_run0 := by decide +kernel

private theorem box36653_5_gram54_run : box36653_5_gram53_left.bind (run row36653Orientation.signs 5 0xa154605265a854a882a5) = box36653_5_gram54_run0 :=
  box36653_5_gram54_run0_eq

private def box36653_5_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram54_run0 0 0 0 5 (69117883029706) false).map Grid.toRows)
private def box36653_5_gram54_left : Option (Grid 11) := box36653_5_gram54_leftRows.map Grid.ofRows
private theorem box36653_5_gram54_left_eq : splitChild? row36653Orientation.signs box36653_5_gram54_run0 0 0 0 5 (69117883029706) false = box36653_5_gram54_left := by decide +kernel

private def box36653_5_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram54_run0 0 0 0 5 (69117883029706) true).map Grid.toRows)
private def box36653_5_gram54_right : Option (Grid 11) := box36653_5_gram54_rightRows.map Grid.ofRows
private theorem box36653_5_gram54_right_eq : splitChild? row36653Orientation.signs box36653_5_gram54_run0 0 0 0 5 (69117883029706) true = box36653_5_gram54_right := by decide +kernel

private def box36653_5_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram54_left.bind (run row36653Orientation.signs 8 0xa052a285536053104051318081502150))).map Grid.toRows)
private def box36653_5_gram55_run0 : Option (Grid 11) := box36653_5_gram55_run0Rows.map Grid.ofRows
private theorem box36653_5_gram55_run0_eq : (box36653_5_gram54_left.bind (run row36653Orientation.signs 8 0xa052a285536053104051318081502150)) = box36653_5_gram55_run0 := by decide +kernel

private theorem box36653_5_gram55_run : box36653_5_gram54_left.bind (run row36653Orientation.signs 8 0xa052a285536053104051318081502150) = box36653_5_gram55_run0 :=
  box36653_5_gram55_run0_eq

private def box36653_5_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram55_run0 0 0 0 8 (120189499548353) false).map Grid.toRows)
private def box36653_5_gram55_left : Option (Grid 11) := box36653_5_gram55_leftRows.map Grid.ofRows
private theorem box36653_5_gram55_left_eq : splitChild? row36653Orientation.signs box36653_5_gram55_run0 0 0 0 8 (120189499548353) false = box36653_5_gram55_left := by decide +kernel

private def box36653_5_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram55_run0 0 0 0 8 (120189499548353) true).map Grid.toRows)
private def box36653_5_gram55_right : Option (Grid 11) := box36653_5_gram55_rightRows.map Grid.ofRows
private theorem box36653_5_gram55_right_eq : splitChild? row36653Orientation.signs box36653_5_gram55_run0 0 0 0 8 (120189499548353) true = box36653_5_gram55_right := by decide +kernel

private def box36653_5_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram55_left.bind (run row36653Orientation.signs 8 0xa054a083a052a34243804210321040a5a285a0838210))).map Grid.toRows)
private def box36653_5_gram56_run0 : Option (Grid 11) := box36653_5_gram56_run0Rows.map Grid.ofRows
private theorem box36653_5_gram56_run0_eq : (box36653_5_gram55_left.bind (run row36653Orientation.signs 8 0xa054a083a052a34243804210321040a5a285a0838210)) = box36653_5_gram56_run0 := by decide +kernel

private def box36653_5_gram56_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram56_run0.bind (run row36653Orientation.signs 3 0xa054a083a052))).map Grid.toRows)
private def box36653_5_gram56_run8 : Option (Grid 11) := box36653_5_gram56_run8Rows.map Grid.ofRows
private theorem box36653_5_gram56_run8_eq : (box36653_5_gram56_run0.bind (run row36653Orientation.signs 3 0xa054a083a052)) = box36653_5_gram56_run8 := by decide +kernel

private theorem box36653_5_gram56_run : box36653_5_gram55_left.bind (run row36653Orientation.signs 11 0xa054a083a052a34243804210321040a5a285a0838210) = box36653_5_gram56_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0xa054a083a052a34243804210321040a5a285a0838210 box36653_5_gram56_run0_eq (box36653_5_gram56_run8_eq)

def box36653_5_gram56 : Tree 11 := .close 11 0xa054a083a052a34243804210321040a5a285a0838210
private theorem box36653_5_gram56_checked : box36653_5_gram56.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram55_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram56_run (by decide +kernel)

private def box36653_5_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram55_right.bind (run row36653Orientation.signs 5 0xa054a052a285a0838210))).map Grid.toRows)
private def box36653_5_gram57_run0 : Option (Grid 11) := box36653_5_gram57_run0Rows.map Grid.ofRows
private theorem box36653_5_gram57_run0_eq : (box36653_5_gram55_right.bind (run row36653Orientation.signs 5 0xa054a052a285a0838210)) = box36653_5_gram57_run0 := by decide +kernel

private theorem box36653_5_gram57_run : box36653_5_gram55_right.bind (run row36653Orientation.signs 5 0xa054a052a285a0838210) = box36653_5_gram57_run0 :=
  box36653_5_gram57_run0_eq

private def box36653_5_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram57_run0 0 0 5 8 (-171261116067001) false).map Grid.toRows)
private def box36653_5_gram57_left : Option (Grid 11) := box36653_5_gram57_leftRows.map Grid.ofRows
private theorem box36653_5_gram57_left_eq : splitChild? row36653Orientation.signs box36653_5_gram57_run0 0 0 5 8 (-171261116067001) false = box36653_5_gram57_left := by decide +kernel

private def box36653_5_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram57_run0 0 0 5 8 (-171261116067001) true).map Grid.toRows)
private def box36653_5_gram57_right : Option (Grid 11) := box36653_5_gram57_rightRows.map Grid.ofRows
private theorem box36653_5_gram57_right_eq : splitChild? row36653Orientation.signs box36653_5_gram57_run0 0 0 5 8 (-171261116067001) true = box36653_5_gram57_right := by decide +kernel

private def box36653_5_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram57_left.bind (run row36653Orientation.signs 8 0xa083a34243804210321040a5a28540818150))).map Grid.toRows)
private def box36653_5_gram58_run0 : Option (Grid 11) := box36653_5_gram58_run0Rows.map Grid.ofRows
private theorem box36653_5_gram58_run0_eq : (box36653_5_gram57_left.bind (run row36653Orientation.signs 8 0xa083a34243804210321040a5a28540818150)) = box36653_5_gram58_run0 := by decide +kernel

private def box36653_5_gram58_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram58_run0.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_5_gram58_run8 : Option (Grid 11) := box36653_5_gram58_run8Rows.map Grid.ofRows
private theorem box36653_5_gram58_run8_eq : (box36653_5_gram58_run0.bind (run row36653Orientation.signs 1 0xa083)) = box36653_5_gram58_run8 := by decide +kernel

private theorem box36653_5_gram58_run : box36653_5_gram57_left.bind (run row36653Orientation.signs 9 0xa083a34243804210321040a5a28540818150) = box36653_5_gram58_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa083a34243804210321040a5a28540818150 box36653_5_gram58_run0_eq (box36653_5_gram58_run8_eq)

def box36653_5_gram58 : Tree 11 := .close 9 0xa083a34243804210321040a5a28540818150
private theorem box36653_5_gram58_checked : box36653_5_gram58.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram57_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram58_run (by decide +kernel)

private def box36653_5_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram57_right.bind (run row36653Orientation.signs 5 0x835053a850a8a0855380))).map Grid.toRows)
private def box36653_5_gram59_run0 : Option (Grid 11) := box36653_5_gram59_run0Rows.map Grid.ofRows
private theorem box36653_5_gram59_run0_eq : (box36653_5_gram57_right.bind (run row36653Orientation.signs 5 0x835053a850a8a0855380)) = box36653_5_gram59_run0 := by decide +kernel

private theorem box36653_5_gram59_run : box36653_5_gram57_right.bind (run row36653Orientation.signs 5 0x835053a850a8a0855380) = box36653_5_gram59_run0 :=
  box36653_5_gram59_run0_eq

def box36653_5_gram59 : Tree 11 := .close 5 0x835053a850a8a0855380
private theorem box36653_5_gram59_checked : box36653_5_gram59.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram57_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram59_run (by decide +kernel)

def box36653_5_gram57 : Tree 11 := .split 5 0xa054a052a285a0838210 5 8 (-171261116067001) box36653_5_gram58 box36653_5_gram59
private theorem box36653_5_gram57_checked : box36653_5_gram57.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram55_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram57_run box36653_5_gram57_left_eq box36653_5_gram57_right_eq box36653_5_gram58_checked box36653_5_gram59_checked

def box36653_5_gram55 : Tree 11 := .split 8 0xa052a285536053104051318081502150 0 8 (120189499548353) box36653_5_gram56 box36653_5_gram57
private theorem box36653_5_gram55_checked : box36653_5_gram55.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram54_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram55_run box36653_5_gram55_left_eq box36653_5_gram55_right_eq box36653_5_gram56_checked box36653_5_gram57_checked

private def box36653_5_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram54_right.bind (run row36653Orientation.signs 4 0x5310318081502150))).map Grid.toRows)
private def box36653_5_gram60_run0 : Option (Grid 11) := box36653_5_gram60_run0Rows.map Grid.ofRows
private theorem box36653_5_gram60_run0_eq : (box36653_5_gram54_right.bind (run row36653Orientation.signs 4 0x5310318081502150)) = box36653_5_gram60_run0 := by decide +kernel

private theorem box36653_5_gram60_run : box36653_5_gram54_right.bind (run row36653Orientation.signs 4 0x5310318081502150) = box36653_5_gram60_run0 :=
  box36653_5_gram60_run0_eq

private def box36653_5_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram60_run0 0 0 0 8 (120189499548353) false).map Grid.toRows)
private def box36653_5_gram60_left : Option (Grid 11) := box36653_5_gram60_leftRows.map Grid.ofRows
private theorem box36653_5_gram60_left_eq : splitChild? row36653Orientation.signs box36653_5_gram60_run0 0 0 0 8 (120189499548353) false = box36653_5_gram60_left := by decide +kernel

private def box36653_5_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram60_run0 0 0 0 8 (120189499548353) true).map Grid.toRows)
private def box36653_5_gram60_right : Option (Grid 11) := box36653_5_gram60_rightRows.map Grid.ofRows
private theorem box36653_5_gram60_right_eq : splitChild? row36653Orientation.signs box36653_5_gram60_run0 0 0 0 8 (120189499548353) true = box36653_5_gram60_right := by decide +kernel

private def box36653_5_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram60_left.bind (run row36653Orientation.signs 4 0xa052a285a0838210))).map Grid.toRows)
private def box36653_5_gram61_run0 : Option (Grid 11) := box36653_5_gram61_run0Rows.map Grid.ofRows
private theorem box36653_5_gram61_run0_eq : (box36653_5_gram60_left.bind (run row36653Orientation.signs 4 0xa052a285a0838210)) = box36653_5_gram61_run0 := by decide +kernel

private theorem box36653_5_gram61_run : box36653_5_gram60_left.bind (run row36653Orientation.signs 4 0xa052a285a0838210) = box36653_5_gram61_run0 :=
  box36653_5_gram61_run0_eq

private def box36653_5_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram61_run0 0 0 5 8 (-171261116067001) false).map Grid.toRows)
private def box36653_5_gram61_left : Option (Grid 11) := box36653_5_gram61_leftRows.map Grid.ofRows
private theorem box36653_5_gram61_left_eq : splitChild? row36653Orientation.signs box36653_5_gram61_run0 0 0 5 8 (-171261116067001) false = box36653_5_gram61_left := by decide +kernel

private def box36653_5_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram61_run0 0 0 5 8 (-171261116067001) true).map Grid.toRows)
private def box36653_5_gram61_right : Option (Grid 11) := box36653_5_gram61_rightRows.map Grid.ofRows
private theorem box36653_5_gram61_right_eq : splitChild? row36653Orientation.signs box36653_5_gram61_run0 0 0 5 8 (-171261116067001) true = box36653_5_gram61_right := by decide +kernel

private def box36653_5_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram61_left.bind (run row36653Orientation.signs 8 0xa650a630a685a054a0836052a321a12065a854a8a28531808150))).map Grid.toRows)
private def box36653_5_gram62_run0 : Option (Grid 11) := box36653_5_gram62_run0Rows.map Grid.ofRows
private theorem box36653_5_gram62_run0_eq : (box36653_5_gram61_left.bind (run row36653Orientation.signs 8 0xa650a630a685a054a0836052a321a12065a854a8a28531808150)) = box36653_5_gram62_run0 := by decide +kernel

private def box36653_5_gram62_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram62_run0.bind (run row36653Orientation.signs 5 0xa650a630a685a054a083))).map Grid.toRows)
private def box36653_5_gram62_run8 : Option (Grid 11) := box36653_5_gram62_run8Rows.map Grid.ofRows
private theorem box36653_5_gram62_run8_eq : (box36653_5_gram62_run0.bind (run row36653Orientation.signs 5 0xa650a630a685a054a083)) = box36653_5_gram62_run8 := by decide +kernel

private theorem box36653_5_gram62_run : box36653_5_gram61_left.bind (run row36653Orientation.signs 13 0xa650a630a685a054a0836052a321a12065a854a8a28531808150) = box36653_5_gram62_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0xa650a630a685a054a0836052a321a12065a854a8a28531808150 box36653_5_gram62_run0_eq (box36653_5_gram62_run8_eq)

def box36653_5_gram62 : Tree 11 := .close 13 0xa650a630a685a054a0836052a321a12065a854a8a28531808150
private theorem box36653_5_gram62_checked : box36653_5_gram62.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram61_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram62_run (by decide +kernel)

private def box36653_5_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram61_right.bind (run row36653Orientation.signs 3 0xa85050a8a085))).map Grid.toRows)
private def box36653_5_gram63_run0 : Option (Grid 11) := box36653_5_gram63_run0Rows.map Grid.ofRows
private theorem box36653_5_gram63_run0_eq : (box36653_5_gram61_right.bind (run row36653Orientation.signs 3 0xa85050a8a085)) = box36653_5_gram63_run0 := by decide +kernel

private theorem box36653_5_gram63_run : box36653_5_gram61_right.bind (run row36653Orientation.signs 3 0xa85050a8a085) = box36653_5_gram63_run0 :=
  box36653_5_gram63_run0_eq

def box36653_5_gram63 : Tree 11 := .close 3 0xa85050a8a085
private theorem box36653_5_gram63_checked : box36653_5_gram63.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram61_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram63_run (by decide +kernel)

def box36653_5_gram61 : Tree 11 := .split 4 0xa052a285a0838210 5 8 (-171261116067001) box36653_5_gram62 box36653_5_gram63
private theorem box36653_5_gram61_checked : box36653_5_gram61.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram60_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram61_run box36653_5_gram61_left_eq box36653_5_gram61_right_eq box36653_5_gram62_checked box36653_5_gram63_checked

private def box36653_5_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram60_right.bind (run row36653Orientation.signs 8 0xa054a05243804210a285a083408181508210))).map Grid.toRows)
private def box36653_5_gram64_run0 : Option (Grid 11) := box36653_5_gram64_run0Rows.map Grid.ofRows
private theorem box36653_5_gram64_run0_eq : (box36653_5_gram60_right.bind (run row36653Orientation.signs 8 0xa054a05243804210a285a083408181508210)) = box36653_5_gram64_run0 := by decide +kernel

private def box36653_5_gram64_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram64_run0.bind (run row36653Orientation.signs 1 0xa054))).map Grid.toRows)
private def box36653_5_gram64_run8 : Option (Grid 11) := box36653_5_gram64_run8Rows.map Grid.ofRows
private theorem box36653_5_gram64_run8_eq : (box36653_5_gram64_run0.bind (run row36653Orientation.signs 1 0xa054)) = box36653_5_gram64_run8 := by decide +kernel

private theorem box36653_5_gram64_run : box36653_5_gram60_right.bind (run row36653Orientation.signs 9 0xa054a05243804210a285a083408181508210) = box36653_5_gram64_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa054a05243804210a285a083408181508210 box36653_5_gram64_run0_eq (box36653_5_gram64_run8_eq)

private def box36653_5_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram64_run8 0 0 5 8 (-171261116067001) false).map Grid.toRows)
private def box36653_5_gram64_left : Option (Grid 11) := box36653_5_gram64_leftRows.map Grid.ofRows
private theorem box36653_5_gram64_left_eq : splitChild? row36653Orientation.signs box36653_5_gram64_run8 0 0 5 8 (-171261116067001) false = box36653_5_gram64_left := by decide +kernel

private def box36653_5_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram64_run8 0 0 5 8 (-171261116067001) true).map Grid.toRows)
private def box36653_5_gram64_right : Option (Grid 11) := box36653_5_gram64_rightRows.map Grid.ofRows
private theorem box36653_5_gram64_right_eq : splitChild? row36653Orientation.signs box36653_5_gram64_run8 0 0 5 8 (-171261116067001) true = box36653_5_gram64_right := by decide +kernel

private def box36653_5_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram64_left.bind (run row36653Orientation.signs 8 0xa054a083a36054a8a386a68560526580))).map Grid.toRows)
private def box36653_5_gram65_run0 : Option (Grid 11) := box36653_5_gram65_run0Rows.map Grid.ofRows
private theorem box36653_5_gram65_run0_eq : (box36653_5_gram64_left.bind (run row36653Orientation.signs 8 0xa054a083a36054a8a386a68560526580)) = box36653_5_gram65_run0 := by decide +kernel

private theorem box36653_5_gram65_run : box36653_5_gram64_left.bind (run row36653Orientation.signs 8 0xa054a083a36054a8a386a68560526580) = box36653_5_gram65_run0 :=
  box36653_5_gram65_run0_eq

def box36653_5_gram65 : Tree 11 := .close 8 0xa054a083a36054a8a386a68560526580
private theorem box36653_5_gram65_checked : box36653_5_gram65.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram64_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram65_run (by decide +kernel)

private def box36653_5_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram64_right.bind (run row36653Orientation.signs 8 0x60a36052a051a380a360a6506350a1506530a12053a8a083a342536032604286605264a8a685a285))).map Grid.toRows)
private def box36653_5_gram66_run0 : Option (Grid 11) := box36653_5_gram66_run0Rows.map Grid.ofRows
private theorem box36653_5_gram66_run0_eq : (box36653_5_gram64_right.bind (run row36653Orientation.signs 8 0x60a36052a051a380a360a6506350a1506530a12053a8a083a342536032604286605264a8a685a285)) = box36653_5_gram66_run0 := by decide +kernel

private def box36653_5_gram66_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram66_run0.bind (run row36653Orientation.signs 8 0x60a36052a051a380a360a6506350a1506530a12053a8a083))).map Grid.toRows)
private def box36653_5_gram66_run8 : Option (Grid 11) := box36653_5_gram66_run8Rows.map Grid.ofRows
private theorem box36653_5_gram66_run8_eq : (box36653_5_gram66_run0.bind (run row36653Orientation.signs 8 0x60a36052a051a380a360a6506350a1506530a12053a8a083)) = box36653_5_gram66_run8 := by decide +kernel

private def box36653_5_gram66_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram66_run8.bind (run row36653Orientation.signs 4 0x60a36052a051a380))).map Grid.toRows)
private def box36653_5_gram66_run16 : Option (Grid 11) := box36653_5_gram66_run16Rows.map Grid.ofRows
private theorem box36653_5_gram66_run16_eq : (box36653_5_gram66_run8.bind (run row36653Orientation.signs 4 0x60a36052a051a380)) = box36653_5_gram66_run16 := by decide +kernel

private theorem box36653_5_gram66_run : box36653_5_gram64_right.bind (run row36653Orientation.signs 20 0x60a36052a051a380a360a6506350a1506530a12053a8a083a342536032604286605264a8a685a285) = box36653_5_gram66_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x60a36052a051a380a360a6506350a1506530a12053a8a083a342536032604286605264a8a685a285 box36653_5_gram66_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x60a36052a051a380a360a6506350a1506530a12053a8a083 box36653_5_gram66_run8_eq (box36653_5_gram66_run16_eq))

def box36653_5_gram66 : Tree 11 := .close 20 0x60a36052a051a380a360a6506350a1506530a12053a8a083a342536032604286605264a8a685a285
private theorem box36653_5_gram66_checked : box36653_5_gram66.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram64_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram66_run (by decide +kernel)

def box36653_5_gram64 : Tree 11 := .split 9 0xa054a05243804210a285a083408181508210 5 8 (-171261116067001) box36653_5_gram65 box36653_5_gram66
private theorem box36653_5_gram64_checked : box36653_5_gram64.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram60_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram64_run box36653_5_gram64_left_eq box36653_5_gram64_right_eq box36653_5_gram65_checked box36653_5_gram66_checked

def box36653_5_gram60 : Tree 11 := .split 4 0x5310318081502150 0 8 (120189499548353) box36653_5_gram61 box36653_5_gram64
private theorem box36653_5_gram60_checked : box36653_5_gram60.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram54_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram60_run box36653_5_gram60_left_eq box36653_5_gram60_right_eq box36653_5_gram61_checked box36653_5_gram64_checked

def box36653_5_gram54 : Tree 11 := .split 5 0xa154605265a854a882a5 0 5 (69117883029706) box36653_5_gram55 box36653_5_gram60
private theorem box36653_5_gram54_checked : box36653_5_gram54.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram53_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram54_run box36653_5_gram54_left_eq box36653_5_gram54_right_eq box36653_5_gram55_checked box36653_5_gram60_checked

private def box36653_5_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram53_right.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_5_gram67_run0 : Option (Grid 11) := box36653_5_gram67_run0Rows.map Grid.ofRows
private theorem box36653_5_gram67_run0_eq : (box36653_5_gram53_right.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_5_gram67_run0 := by decide +kernel

private theorem box36653_5_gram67_run : box36653_5_gram53_right.bind (run row36653Orientation.signs 1 0x53a8) = box36653_5_gram67_run0 :=
  box36653_5_gram67_run0_eq

private def box36653_5_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram67_run0 0 0 0 5 (69117883029706) false).map Grid.toRows)
private def box36653_5_gram67_left : Option (Grid 11) := box36653_5_gram67_leftRows.map Grid.ofRows
private theorem box36653_5_gram67_left_eq : splitChild? row36653Orientation.signs box36653_5_gram67_run0 0 0 0 5 (69117883029706) false = box36653_5_gram67_left := by decide +kernel

private def box36653_5_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram67_run0 0 0 0 5 (69117883029706) true).map Grid.toRows)
private def box36653_5_gram67_right : Option (Grid 11) := box36653_5_gram67_rightRows.map Grid.ofRows
private theorem box36653_5_gram67_right_eq : splitChild? row36653Orientation.signs box36653_5_gram67_run0 0 0 0 5 (69117883029706) true = box36653_5_gram67_right := by decide +kernel

private theorem box36653_5_gram68_run : box36653_5_gram67_left.bind (run row36653Orientation.signs 0 0x0) = box36653_5_gram67_left :=
  run_from_zero row36653Orientation.signs 0 box36653_5_gram67_left

private def box36653_5_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram67_left 0 0 0 8 (120189499548353) false).map Grid.toRows)
private def box36653_5_gram68_left : Option (Grid 11) := box36653_5_gram68_leftRows.map Grid.ofRows
private theorem box36653_5_gram68_left_eq : splitChild? row36653Orientation.signs box36653_5_gram67_left 0 0 0 8 (120189499548353) false = box36653_5_gram68_left := by decide +kernel

private def box36653_5_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram67_left 0 0 0 8 (120189499548353) true).map Grid.toRows)
private def box36653_5_gram68_right : Option (Grid 11) := box36653_5_gram68_rightRows.map Grid.ofRows
private theorem box36653_5_gram68_right_eq : splitChild? row36653Orientation.signs box36653_5_gram67_left 0 0 0 8 (120189499548353) true = box36653_5_gram68_right := by decide +kernel

private def box36653_5_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram68_left.bind (run row36653Orientation.signs 5 0x80535380531031808150))).map Grid.toRows)
private def box36653_5_gram69_run0 : Option (Grid 11) := box36653_5_gram69_run0Rows.map Grid.ofRows
private theorem box36653_5_gram69_run0_eq : (box36653_5_gram68_left.bind (run row36653Orientation.signs 5 0x80535380531031808150)) = box36653_5_gram69_run0 := by decide +kernel

private theorem box36653_5_gram69_run : box36653_5_gram68_left.bind (run row36653Orientation.signs 5 0x80535380531031808150) = box36653_5_gram69_run0 :=
  box36653_5_gram69_run0_eq

def box36653_5_gram69 : Tree 11 := .close 5 0x80535380531031808150
private theorem box36653_5_gram69_checked : box36653_5_gram69.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram68_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram69_run (by decide +kernel)

private def box36653_5_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram68_right.bind (run row36653Orientation.signs 5 0x50835380531031808150))).map Grid.toRows)
private def box36653_5_gram70_run0 : Option (Grid 11) := box36653_5_gram70_run0Rows.map Grid.ofRows
private theorem box36653_5_gram70_run0_eq : (box36653_5_gram68_right.bind (run row36653Orientation.signs 5 0x50835380531031808150)) = box36653_5_gram70_run0 := by decide +kernel

private theorem box36653_5_gram70_run : box36653_5_gram68_right.bind (run row36653Orientation.signs 5 0x50835380531031808150) = box36653_5_gram70_run0 :=
  box36653_5_gram70_run0_eq

def box36653_5_gram70 : Tree 11 := .close 5 0x50835380531031808150
private theorem box36653_5_gram70_checked : box36653_5_gram70.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram68_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram70_run (by decide +kernel)

def box36653_5_gram68 : Tree 11 := .split 0 0x0 0 8 (120189499548353) box36653_5_gram69 box36653_5_gram70
private theorem box36653_5_gram68_checked : box36653_5_gram68.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram67_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram68_run box36653_5_gram68_left_eq box36653_5_gram68_right_eq box36653_5_gram69_checked box36653_5_gram70_checked

private theorem box36653_5_gram71_run : box36653_5_gram67_right.bind (run row36653Orientation.signs 0 0x0) = box36653_5_gram67_right :=
  run_from_zero row36653Orientation.signs 0 box36653_5_gram67_right

private def box36653_5_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram67_right 0 0 0 8 (120189499548353) false).map Grid.toRows)
private def box36653_5_gram71_left : Option (Grid 11) := box36653_5_gram71_leftRows.map Grid.ofRows
private theorem box36653_5_gram71_left_eq : splitChild? row36653Orientation.signs box36653_5_gram67_right 0 0 0 8 (120189499548353) false = box36653_5_gram71_left := by decide +kernel

private def box36653_5_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram67_right 0 0 0 8 (120189499548353) true).map Grid.toRows)
private def box36653_5_gram71_right : Option (Grid 11) := box36653_5_gram71_rightRows.map Grid.ofRows
private theorem box36653_5_gram71_right_eq : splitChild? row36653Orientation.signs box36653_5_gram67_right 0 0 0 8 (120189499548353) true = box36653_5_gram71_right := by decide +kernel

private def box36653_5_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram71_left.bind (run row36653Orientation.signs 7 0xa052a28553108210a08331808150))).map Grid.toRows)
private def box36653_5_gram72_run0 : Option (Grid 11) := box36653_5_gram72_run0Rows.map Grid.ofRows
private theorem box36653_5_gram72_run0_eq : (box36653_5_gram71_left.bind (run row36653Orientation.signs 7 0xa052a28553108210a08331808150)) = box36653_5_gram72_run0 := by decide +kernel

private theorem box36653_5_gram72_run : box36653_5_gram71_left.bind (run row36653Orientation.signs 7 0xa052a28553108210a08331808150) = box36653_5_gram72_run0 :=
  box36653_5_gram72_run0_eq

private def box36653_5_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram72_run0 0 0 5 8 (-120189499548354) false).map Grid.toRows)
private def box36653_5_gram72_left : Option (Grid 11) := box36653_5_gram72_leftRows.map Grid.ofRows
private theorem box36653_5_gram72_left_eq : splitChild? row36653Orientation.signs box36653_5_gram72_run0 0 0 5 8 (-120189499548354) false = box36653_5_gram72_left := by decide +kernel

private def box36653_5_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram72_run0 0 0 5 8 (-120189499548354) true).map Grid.toRows)
private def box36653_5_gram72_right : Option (Grid 11) := box36653_5_gram72_rightRows.map Grid.ofRows
private theorem box36653_5_gram72_right_eq : splitChild? row36653Orientation.signs box36653_5_gram72_run0 0 0 5 8 (-120189499548354) true = box36653_5_gram72_right := by decide +kernel

private def box36653_5_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram72_left.bind (run row36653Orientation.signs 2 0x80a5a085))).map Grid.toRows)
private def box36653_5_gram73_run0 : Option (Grid 11) := box36653_5_gram73_run0Rows.map Grid.ofRows
private theorem box36653_5_gram73_run0_eq : (box36653_5_gram72_left.bind (run row36653Orientation.signs 2 0x80a5a085)) = box36653_5_gram73_run0 := by decide +kernel

private theorem box36653_5_gram73_run : box36653_5_gram72_left.bind (run row36653Orientation.signs 2 0x80a5a085) = box36653_5_gram73_run0 :=
  box36653_5_gram73_run0_eq

def box36653_5_gram73 : Tree 11 := .close 2 0x80a5a085
private theorem box36653_5_gram73_checked : box36653_5_gram73.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram72_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram73_run (by decide +kernel)

private def box36653_5_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram72_right.bind (run row36653Orientation.signs 5 0x30a5a385a08550835380))).map Grid.toRows)
private def box36653_5_gram74_run0 : Option (Grid 11) := box36653_5_gram74_run0Rows.map Grid.ofRows
private theorem box36653_5_gram74_run0_eq : (box36653_5_gram72_right.bind (run row36653Orientation.signs 5 0x30a5a385a08550835380)) = box36653_5_gram74_run0 := by decide +kernel

private theorem box36653_5_gram74_run : box36653_5_gram72_right.bind (run row36653Orientation.signs 5 0x30a5a385a08550835380) = box36653_5_gram74_run0 :=
  box36653_5_gram74_run0_eq

def box36653_5_gram74 : Tree 11 := .close 5 0x30a5a385a08550835380
private theorem box36653_5_gram74_checked : box36653_5_gram74.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram72_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram74_run (by decide +kernel)

def box36653_5_gram72 : Tree 11 := .split 7 0xa052a28553108210a08331808150 5 8 (-120189499548354) box36653_5_gram73 box36653_5_gram74
private theorem box36653_5_gram72_checked : box36653_5_gram72.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram71_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram72_run box36653_5_gram72_left_eq box36653_5_gram72_right_eq box36653_5_gram73_checked box36653_5_gram74_checked

private def box36653_5_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram71_right.bind (run row36653Orientation.signs 4 0x5310821031808150))).map Grid.toRows)
private def box36653_5_gram75_run0 : Option (Grid 11) := box36653_5_gram75_run0Rows.map Grid.ofRows
private theorem box36653_5_gram75_run0_eq : (box36653_5_gram71_right.bind (run row36653Orientation.signs 4 0x5310821031808150)) = box36653_5_gram75_run0 := by decide +kernel

private theorem box36653_5_gram75_run : box36653_5_gram71_right.bind (run row36653Orientation.signs 4 0x5310821031808150) = box36653_5_gram75_run0 :=
  box36653_5_gram75_run0_eq

private def box36653_5_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram75_run0 0 0 5 8 (-120189499548354) false).map Grid.toRows)
private def box36653_5_gram75_left : Option (Grid 11) := box36653_5_gram75_leftRows.map Grid.ofRows
private theorem box36653_5_gram75_left_eq : splitChild? row36653Orientation.signs box36653_5_gram75_run0 0 0 5 8 (-120189499548354) false = box36653_5_gram75_left := by decide +kernel

private def box36653_5_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram75_run0 0 0 5 8 (-120189499548354) true).map Grid.toRows)
private def box36653_5_gram75_right : Option (Grid 11) := box36653_5_gram75_rightRows.map Grid.ofRows
private theorem box36653_5_gram75_right_eq : splitChild? row36653Orientation.signs box36653_5_gram75_run0 0 0 5 8 (-120189499548354) true = box36653_5_gram75_right := by decide +kernel

private def box36653_5_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram75_left.bind (run row36653Orientation.signs 8 0xa083a350a0855083a05253805310a28531808150))).map Grid.toRows)
private def box36653_5_gram76_run0 : Option (Grid 11) := box36653_5_gram76_run0Rows.map Grid.ofRows
private theorem box36653_5_gram76_run0_eq : (box36653_5_gram75_left.bind (run row36653Orientation.signs 8 0xa083a350a0855083a05253805310a28531808150)) = box36653_5_gram76_run0 := by decide +kernel

private def box36653_5_gram76_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram76_run0.bind (run row36653Orientation.signs 2 0xa083a350))).map Grid.toRows)
private def box36653_5_gram76_run8 : Option (Grid 11) := box36653_5_gram76_run8Rows.map Grid.ofRows
private theorem box36653_5_gram76_run8_eq : (box36653_5_gram76_run0.bind (run row36653Orientation.signs 2 0xa083a350)) = box36653_5_gram76_run8 := by decide +kernel

private theorem box36653_5_gram76_run : box36653_5_gram75_left.bind (run row36653Orientation.signs 10 0xa083a350a0855083a05253805310a28531808150) = box36653_5_gram76_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0xa083a350a0855083a05253805310a28531808150 box36653_5_gram76_run0_eq (box36653_5_gram76_run8_eq)

def box36653_5_gram76 : Tree 11 := .close 10 0xa083a350a0855083a05253805310a28531808150
private theorem box36653_5_gram76_checked : box36653_5_gram76.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram75_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram76_run (by decide +kernel)

private def box36653_5_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram75_right.bind (run row36653Orientation.signs 3 0x53a8a3855380))).map Grid.toRows)
private def box36653_5_gram77_run0 : Option (Grid 11) := box36653_5_gram77_run0Rows.map Grid.ofRows
private theorem box36653_5_gram77_run0_eq : (box36653_5_gram75_right.bind (run row36653Orientation.signs 3 0x53a8a3855380)) = box36653_5_gram77_run0 := by decide +kernel

private theorem box36653_5_gram77_run : box36653_5_gram75_right.bind (run row36653Orientation.signs 3 0x53a8a3855380) = box36653_5_gram77_run0 :=
  box36653_5_gram77_run0_eq

def box36653_5_gram77 : Tree 11 := .close 3 0x53a8a3855380
private theorem box36653_5_gram77_checked : box36653_5_gram77.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram75_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram77_run (by decide +kernel)

def box36653_5_gram75 : Tree 11 := .split 4 0x5310821031808150 5 8 (-120189499548354) box36653_5_gram76 box36653_5_gram77
private theorem box36653_5_gram75_checked : box36653_5_gram75.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram71_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram75_run box36653_5_gram75_left_eq box36653_5_gram75_right_eq box36653_5_gram76_checked box36653_5_gram77_checked

def box36653_5_gram71 : Tree 11 := .split 0 0x0 0 8 (120189499548353) box36653_5_gram72 box36653_5_gram75
private theorem box36653_5_gram71_checked : box36653_5_gram71.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram67_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram71_run box36653_5_gram71_left_eq box36653_5_gram71_right_eq box36653_5_gram72_checked box36653_5_gram75_checked

def box36653_5_gram67 : Tree 11 := .split 1 0x53a8 0 5 (69117883029706) box36653_5_gram68 box36653_5_gram71
private theorem box36653_5_gram67_checked : box36653_5_gram67.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram53_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram67_run box36653_5_gram67_left_eq box36653_5_gram67_right_eq box36653_5_gram68_checked box36653_5_gram71_checked

def box36653_5_gram53 : Tree 11 := .split 0 0x0 5 8 (-145725307807677) box36653_5_gram54 box36653_5_gram67
private theorem box36653_5_gram53_checked : box36653_5_gram53.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram52_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram53_run box36653_5_gram53_left_eq box36653_5_gram53_right_eq box36653_5_gram54_checked box36653_5_gram67_checked

private def box36653_5_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram52_right.bind (run row36653Orientation.signs 4 0x6083408381308210))).map Grid.toRows)
private def box36653_5_gram78_run0 : Option (Grid 11) := box36653_5_gram78_run0Rows.map Grid.ofRows
private theorem box36653_5_gram78_run0_eq : (box36653_5_gram52_right.bind (run row36653Orientation.signs 4 0x6083408381308210)) = box36653_5_gram78_run0 := by decide +kernel

private theorem box36653_5_gram78_run : box36653_5_gram52_right.bind (run row36653Orientation.signs 4 0x6083408381308210) = box36653_5_gram78_run0 :=
  box36653_5_gram78_run0_eq

private def box36653_5_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram78_run0 0 0 5 8 (-145725307807677) false).map Grid.toRows)
private def box36653_5_gram78_left : Option (Grid 11) := box36653_5_gram78_leftRows.map Grid.ofRows
private theorem box36653_5_gram78_left_eq : splitChild? row36653Orientation.signs box36653_5_gram78_run0 0 0 5 8 (-145725307807677) false = box36653_5_gram78_left := by decide +kernel

private def box36653_5_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram78_run0 0 0 5 8 (-145725307807677) true).map Grid.toRows)
private def box36653_5_gram78_right : Option (Grid 11) := box36653_5_gram78_rightRows.map Grid.ofRows
private theorem box36653_5_gram78_right_eq : splitChild? row36653Orientation.signs box36653_5_gram78_run0 0 0 5 8 (-145725307807677) true = box36653_5_gram78_right := by decide +kernel

private def box36653_5_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram78_left.bind (run row36653Orientation.signs 8 0xa052a685a285318065a854a882a581a5))).map Grid.toRows)
private def box36653_5_gram79_run0 : Option (Grid 11) := box36653_5_gram79_run0Rows.map Grid.ofRows
private theorem box36653_5_gram79_run0_eq : (box36653_5_gram78_left.bind (run row36653Orientation.signs 8 0xa052a685a285318065a854a882a581a5)) = box36653_5_gram79_run0 := by decide +kernel

private theorem box36653_5_gram79_run : box36653_5_gram78_left.bind (run row36653Orientation.signs 8 0xa052a685a285318065a854a882a581a5) = box36653_5_gram79_run0 :=
  box36653_5_gram79_run0_eq

private def box36653_5_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram79_run0 0 0 0 5 (69117883029706) false).map Grid.toRows)
private def box36653_5_gram79_left : Option (Grid 11) := box36653_5_gram79_leftRows.map Grid.ofRows
private theorem box36653_5_gram79_left_eq : splitChild? row36653Orientation.signs box36653_5_gram79_run0 0 0 0 5 (69117883029706) false = box36653_5_gram79_left := by decide +kernel

private def box36653_5_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram79_run0 0 0 0 5 (69117883029706) true).map Grid.toRows)
private def box36653_5_gram79_right : Option (Grid 11) := box36653_5_gram79_rightRows.map Grid.ofRows
private theorem box36653_5_gram79_right_eq : splitChild? row36653Orientation.signs box36653_5_gram79_run0 0 0 0 5 (69117883029706) true = box36653_5_gram79_right := by decide +kernel

private def box36653_5_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram79_left.bind (run row36653Orientation.signs 8 0xa285821042103210a0546152a052536021505310))).map Grid.toRows)
private def box36653_5_gram80_run0 : Option (Grid 11) := box36653_5_gram80_run0Rows.map Grid.ofRows
private theorem box36653_5_gram80_run0_eq : (box36653_5_gram79_left.bind (run row36653Orientation.signs 8 0xa285821042103210a0546152a052536021505310)) = box36653_5_gram80_run0 := by decide +kernel

private def box36653_5_gram80_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram80_run0.bind (run row36653Orientation.signs 2 0xa2858210))).map Grid.toRows)
private def box36653_5_gram80_run8 : Option (Grid 11) := box36653_5_gram80_run8Rows.map Grid.ofRows
private theorem box36653_5_gram80_run8_eq : (box36653_5_gram80_run0.bind (run row36653Orientation.signs 2 0xa2858210)) = box36653_5_gram80_run8 := by decide +kernel

private theorem box36653_5_gram80_run : box36653_5_gram79_left.bind (run row36653Orientation.signs 10 0xa285821042103210a0546152a052536021505310) = box36653_5_gram80_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0xa285821042103210a0546152a052536021505310 box36653_5_gram80_run0_eq (box36653_5_gram80_run8_eq)

private def box36653_5_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram80_run8 0 0 0 8 (171261116067000) false).map Grid.toRows)
private def box36653_5_gram80_left : Option (Grid 11) := box36653_5_gram80_leftRows.map Grid.ofRows
private theorem box36653_5_gram80_left_eq : splitChild? row36653Orientation.signs box36653_5_gram80_run8 0 0 0 8 (171261116067000) false = box36653_5_gram80_left := by decide +kernel

private def box36653_5_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram80_run8 0 0 0 8 (171261116067000) true).map Grid.toRows)
private def box36653_5_gram80_right : Option (Grid 11) := box36653_5_gram80_rightRows.map Grid.ofRows
private theorem box36653_5_gram80_right_eq : splitChild? row36653Orientation.signs box36653_5_gram80_run8 0 0 0 8 (171261116067000) true = box36653_5_gram80_right := by decide +kernel

private def box36653_5_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram80_left.bind (run row36653Orientation.signs 8 0xa54354a0a380a3605360a450635043506530541053a860a840a5a083a3424380421032104286a285408364314380318081508210))).map Grid.toRows)
private def box36653_5_gram81_run0 : Option (Grid 11) := box36653_5_gram81_run0Rows.map Grid.ofRows
private theorem box36653_5_gram81_run0_eq : (box36653_5_gram80_left.bind (run row36653Orientation.signs 8 0xa54354a0a380a3605360a450635043506530541053a860a840a5a083a3424380421032104286a285408364314380318081508210)) = box36653_5_gram81_run0 := by decide +kernel

private def box36653_5_gram81_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram81_run0.bind (run row36653Orientation.signs 8 0xa54354a0a380a3605360a450635043506530541053a860a840a5a083a342438042103210))).map Grid.toRows)
private def box36653_5_gram81_run8 : Option (Grid 11) := box36653_5_gram81_run8Rows.map Grid.ofRows
private theorem box36653_5_gram81_run8_eq : (box36653_5_gram81_run0.bind (run row36653Orientation.signs 8 0xa54354a0a380a3605360a450635043506530541053a860a840a5a083a342438042103210)) = box36653_5_gram81_run8 := by decide +kernel

private def box36653_5_gram81_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram81_run8.bind (run row36653Orientation.signs 8 0xa54354a0a380a3605360a4506350435065305410))).map Grid.toRows)
private def box36653_5_gram81_run16 : Option (Grid 11) := box36653_5_gram81_run16Rows.map Grid.ofRows
private theorem box36653_5_gram81_run16_eq : (box36653_5_gram81_run8.bind (run row36653Orientation.signs 8 0xa54354a0a380a3605360a4506350435065305410)) = box36653_5_gram81_run16 := by decide +kernel

private def box36653_5_gram81_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram81_run16.bind (run row36653Orientation.signs 2 0xa54354a0))).map Grid.toRows)
private def box36653_5_gram81_run24 : Option (Grid 11) := box36653_5_gram81_run24Rows.map Grid.ofRows
private theorem box36653_5_gram81_run24_eq : (box36653_5_gram81_run16.bind (run row36653Orientation.signs 2 0xa54354a0)) = box36653_5_gram81_run24 := by decide +kernel

private theorem box36653_5_gram81_run : box36653_5_gram80_left.bind (run row36653Orientation.signs 26 0xa54354a0a380a3605360a450635043506530541053a860a840a5a083a3424380421032104286a285408364314380318081508210) = box36653_5_gram81_run24 :=
  run_from_eq row36653Orientation.signs 8 18 0xa54354a0a380a3605360a450635043506530541053a860a840a5a083a3424380421032104286a285408364314380318081508210 box36653_5_gram81_run0_eq (run_from_eq row36653Orientation.signs 8 10 0xa54354a0a380a3605360a450635043506530541053a860a840a5a083a342438042103210 box36653_5_gram81_run8_eq (run_from_eq row36653Orientation.signs 8 2 0xa54354a0a380a3605360a4506350435065305410 box36653_5_gram81_run16_eq (box36653_5_gram81_run24_eq)))

def box36653_5_gram81 : Tree 11 := .close 26 0xa54354a0a380a3605360a450635043506530541053a860a840a5a083a3424380421032104286a285408364314380318081508210
private theorem box36653_5_gram81_checked : box36653_5_gram81.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram80_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram81_run (by decide +kernel)

private def box36653_5_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram80_right.bind (run row36653Orientation.signs 8 0x531053a831a553a4a354a154a163a342543143805360316053a8a6854085618461526052a34243816431423165804380318081508130))).map Grid.toRows)
private def box36653_5_gram82_run0 : Option (Grid 11) := box36653_5_gram82_run0Rows.map Grid.ofRows
private theorem box36653_5_gram82_run0_eq : (box36653_5_gram80_right.bind (run row36653Orientation.signs 8 0x531053a831a553a4a354a154a163a342543143805360316053a8a6854085618461526052a34243816431423165804380318081508130)) = box36653_5_gram82_run0 := by decide +kernel

private def box36653_5_gram82_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram82_run0.bind (run row36653Orientation.signs 8 0x531053a831a553a4a354a154a163a342543143805360316053a8a6854085618461526052a342))).map Grid.toRows)
private def box36653_5_gram82_run8 : Option (Grid 11) := box36653_5_gram82_run8Rows.map Grid.ofRows
private theorem box36653_5_gram82_run8_eq : (box36653_5_gram82_run0.bind (run row36653Orientation.signs 8 0x531053a831a553a4a354a154a163a342543143805360316053a8a6854085618461526052a342)) = box36653_5_gram82_run8 := by decide +kernel

private def box36653_5_gram82_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram82_run8.bind (run row36653Orientation.signs 8 0x531053a831a553a4a354a154a163a342543143805360))).map Grid.toRows)
private def box36653_5_gram82_run16 : Option (Grid 11) := box36653_5_gram82_run16Rows.map Grid.ofRows
private theorem box36653_5_gram82_run16_eq : (box36653_5_gram82_run8.bind (run row36653Orientation.signs 8 0x531053a831a553a4a354a154a163a342543143805360)) = box36653_5_gram82_run16 := by decide +kernel

private def box36653_5_gram82_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram82_run16.bind (run row36653Orientation.signs 3 0x531053a831a5))).map Grid.toRows)
private def box36653_5_gram82_run24 : Option (Grid 11) := box36653_5_gram82_run24Rows.map Grid.ofRows
private theorem box36653_5_gram82_run24_eq : (box36653_5_gram82_run16.bind (run row36653Orientation.signs 3 0x531053a831a5)) = box36653_5_gram82_run24 := by decide +kernel

private theorem box36653_5_gram82_run : box36653_5_gram80_right.bind (run row36653Orientation.signs 27 0x531053a831a553a4a354a154a163a342543143805360316053a8a6854085618461526052a34243816431423165804380318081508130) = box36653_5_gram82_run24 :=
  run_from_eq row36653Orientation.signs 8 19 0x531053a831a553a4a354a154a163a342543143805360316053a8a6854085618461526052a34243816431423165804380318081508130 box36653_5_gram82_run0_eq (run_from_eq row36653Orientation.signs 8 11 0x531053a831a553a4a354a154a163a342543143805360316053a8a6854085618461526052a342 box36653_5_gram82_run8_eq (run_from_eq row36653Orientation.signs 8 3 0x531053a831a553a4a354a154a163a342543143805360 box36653_5_gram82_run16_eq (box36653_5_gram82_run24_eq)))

def box36653_5_gram82 : Tree 11 := .close 27 0x531053a831a553a4a354a154a163a342543143805360316053a8a6854085618461526052a34243816431423165804380318081508130
private theorem box36653_5_gram82_checked : box36653_5_gram82.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram80_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram82_run (by decide +kernel)

def box36653_5_gram80 : Tree 11 := .split 10 0xa285821042103210a0546152a052536021505310 0 8 (171261116067000) box36653_5_gram81 box36653_5_gram82
private theorem box36653_5_gram80_checked : box36653_5_gram80.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram79_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram80_run box36653_5_gram80_left_eq box36653_5_gram80_right_eq box36653_5_gram81_checked box36653_5_gram82_checked

private def box36653_5_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram79_right.bind (run row36653Orientation.signs 8 0x4286a28532605310821042104085615265802150))).map Grid.toRows)
private def box36653_5_gram83_run0 : Option (Grid 11) := box36653_5_gram83_run0Rows.map Grid.ofRows
private theorem box36653_5_gram83_run0_eq : (box36653_5_gram79_right.bind (run row36653Orientation.signs 8 0x4286a28532605310821042104085615265802150)) = box36653_5_gram83_run0 := by decide +kernel

private def box36653_5_gram83_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram83_run0.bind (run row36653Orientation.signs 2 0x4286a285))).map Grid.toRows)
private def box36653_5_gram83_run8 : Option (Grid 11) := box36653_5_gram83_run8Rows.map Grid.ofRows
private theorem box36653_5_gram83_run8_eq : (box36653_5_gram83_run0.bind (run row36653Orientation.signs 2 0x4286a285)) = box36653_5_gram83_run8 := by decide +kernel

private theorem box36653_5_gram83_run : box36653_5_gram79_right.bind (run row36653Orientation.signs 10 0x4286a28532605310821042104085615265802150) = box36653_5_gram83_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x4286a28532605310821042104085615265802150 box36653_5_gram83_run0_eq (box36653_5_gram83_run8_eq)

private def box36653_5_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram83_run8 0 0 0 8 (171261116067000) false).map Grid.toRows)
private def box36653_5_gram83_left : Option (Grid 11) := box36653_5_gram83_leftRows.map Grid.ofRows
private theorem box36653_5_gram83_left_eq : splitChild? row36653Orientation.signs box36653_5_gram83_run8 0 0 0 8 (171261116067000) false = box36653_5_gram83_left := by decide +kernel

private def box36653_5_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram83_run8 0 0 0 8 (171261116067000) true).map Grid.toRows)
private def box36653_5_gram83_right : Option (Grid 11) := box36653_5_gram83_rightRows.map Grid.ofRows
private theorem box36653_5_gram83_right_eq : splitChild? row36653Orientation.signs box36653_5_gram83_run8 0 0 0 8 (171261116067000) true = box36653_5_gram83_right := by decide +kernel

private def box36653_5_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram83_left.bind (run row36653Orientation.signs 8 0xa45354a053604350541053a840a5a083a3424286605264314380318081508210))).map Grid.toRows)
private def box36653_5_gram84_run0 : Option (Grid 11) := box36653_5_gram84_run0Rows.map Grid.ofRows
private theorem box36653_5_gram84_run0_eq : (box36653_5_gram83_left.bind (run row36653Orientation.signs 8 0xa45354a053604350541053a840a5a083a3424286605264314380318081508210)) = box36653_5_gram84_run0 := by decide +kernel

private def box36653_5_gram84_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram84_run0.bind (run row36653Orientation.signs 8 0xa45354a053604350541053a840a5a083))).map Grid.toRows)
private def box36653_5_gram84_run8 : Option (Grid 11) := box36653_5_gram84_run8Rows.map Grid.ofRows
private theorem box36653_5_gram84_run8_eq : (box36653_5_gram84_run0.bind (run row36653Orientation.signs 8 0xa45354a053604350541053a840a5a083)) = box36653_5_gram84_run8 := by decide +kernel

private theorem box36653_5_gram84_run : box36653_5_gram83_left.bind (run row36653Orientation.signs 16 0xa45354a053604350541053a840a5a083a3424286605264314380318081508210) = box36653_5_gram84_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0xa45354a053604350541053a840a5a083a3424286605264314380318081508210 box36653_5_gram84_run0_eq (box36653_5_gram84_run8_eq)

def box36653_5_gram84 : Tree 11 := .close 16 0xa45354a053604350541053a840a5a083a3424286605264314380318081508210
private theorem box36653_5_gram84_checked : box36653_5_gram84.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram83_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram84_run (by decide +kernel)

private def box36653_5_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram83_right.bind (run row36653Orientation.signs 8 0xa15454a3a1634381a361543143805360316053a8a6854085618461526052a3424381643165804380318081508130))).map Grid.toRows)
private def box36653_5_gram85_run0 : Option (Grid 11) := box36653_5_gram85_run0Rows.map Grid.ofRows
private theorem box36653_5_gram85_run0_eq : (box36653_5_gram83_right.bind (run row36653Orientation.signs 8 0xa15454a3a1634381a361543143805360316053a8a6854085618461526052a3424381643165804380318081508130)) = box36653_5_gram85_run0 := by decide +kernel

private def box36653_5_gram85_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram85_run0.bind (run row36653Orientation.signs 8 0xa15454a3a1634381a361543143805360316053a8a6854085618461526052))).map Grid.toRows)
private def box36653_5_gram85_run8 : Option (Grid 11) := box36653_5_gram85_run8Rows.map Grid.ofRows
private theorem box36653_5_gram85_run8_eq : (box36653_5_gram85_run0.bind (run row36653Orientation.signs 8 0xa15454a3a1634381a361543143805360316053a8a6854085618461526052)) = box36653_5_gram85_run8 := by decide +kernel

private def box36653_5_gram85_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram85_run8.bind (run row36653Orientation.signs 7 0xa15454a3a1634381a36154314380))).map Grid.toRows)
private def box36653_5_gram85_run16 : Option (Grid 11) := box36653_5_gram85_run16Rows.map Grid.ofRows
private theorem box36653_5_gram85_run16_eq : (box36653_5_gram85_run8.bind (run row36653Orientation.signs 7 0xa15454a3a1634381a36154314380)) = box36653_5_gram85_run16 := by decide +kernel

private theorem box36653_5_gram85_run : box36653_5_gram83_right.bind (run row36653Orientation.signs 23 0xa15454a3a1634381a361543143805360316053a8a6854085618461526052a3424381643165804380318081508130) = box36653_5_gram85_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0xa15454a3a1634381a361543143805360316053a8a6854085618461526052a3424381643165804380318081508130 box36653_5_gram85_run0_eq (run_from_eq row36653Orientation.signs 8 7 0xa15454a3a1634381a361543143805360316053a8a6854085618461526052 box36653_5_gram85_run8_eq (box36653_5_gram85_run16_eq))

def box36653_5_gram85 : Tree 11 := .close 23 0xa15454a3a1634381a361543143805360316053a8a6854085618461526052a3424381643165804380318081508130
private theorem box36653_5_gram85_checked : box36653_5_gram85.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram83_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram85_run (by decide +kernel)

def box36653_5_gram83 : Tree 11 := .split 10 0x4286a28532605310821042104085615265802150 0 8 (171261116067000) box36653_5_gram84 box36653_5_gram85
private theorem box36653_5_gram83_checked : box36653_5_gram83.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram79_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram83_run box36653_5_gram83_left_eq box36653_5_gram83_right_eq box36653_5_gram84_checked box36653_5_gram85_checked

def box36653_5_gram79 : Tree 11 := .split 8 0xa052a685a285318065a854a882a581a5 0 5 (69117883029706) box36653_5_gram80 box36653_5_gram83
private theorem box36653_5_gram79_checked : box36653_5_gram79.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram78_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram79_run box36653_5_gram79_left_eq box36653_5_gram79_right_eq box36653_5_gram80_checked box36653_5_gram83_checked

private theorem box36653_5_gram86_run : box36653_5_gram78_right.bind (run row36653Orientation.signs 0 0x0) = box36653_5_gram78_right :=
  run_from_zero row36653Orientation.signs 0 box36653_5_gram78_right

private def box36653_5_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram78_right 0 0 0 5 (69117883029706) false).map Grid.toRows)
private def box36653_5_gram86_left : Option (Grid 11) := box36653_5_gram86_leftRows.map Grid.ofRows
private theorem box36653_5_gram86_left_eq : splitChild? row36653Orientation.signs box36653_5_gram78_right 0 0 0 5 (69117883029706) false = box36653_5_gram86_left := by decide +kernel

private def box36653_5_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram78_right 0 0 0 5 (69117883029706) true).map Grid.toRows)
private def box36653_5_gram86_right : Option (Grid 11) := box36653_5_gram86_rightRows.map Grid.ofRows
private theorem box36653_5_gram86_right_eq : splitChild? row36653Orientation.signs box36653_5_gram78_right 0 0 0 5 (69117883029706) true = box36653_5_gram86_right := by decide +kernel

private def box36653_5_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram86_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_5_gram87_run0 : Option (Grid 11) := box36653_5_gram87_run0Rows.map Grid.ofRows
private theorem box36653_5_gram87_run0_eq : (box36653_5_gram86_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_5_gram87_run0 := by decide +kernel

private theorem box36653_5_gram87_run : box36653_5_gram86_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_5_gram87_run0 :=
  box36653_5_gram87_run0_eq

private def box36653_5_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram87_run0 0 0 0 8 (171261116067000) false).map Grid.toRows)
private def box36653_5_gram87_left : Option (Grid 11) := box36653_5_gram87_leftRows.map Grid.ofRows
private theorem box36653_5_gram87_left_eq : splitChild? row36653Orientation.signs box36653_5_gram87_run0 0 0 0 8 (171261116067000) false = box36653_5_gram87_left := by decide +kernel

private def box36653_5_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram87_run0 0 0 0 8 (171261116067000) true).map Grid.toRows)
private def box36653_5_gram87_right : Option (Grid 11) := box36653_5_gram87_rightRows.map Grid.ofRows
private theorem box36653_5_gram87_right_eq : splitChild? row36653Orientation.signs box36653_5_gram87_run0 0 0 0 8 (171261116067000) true = box36653_5_gram87_right := by decide +kernel

private def box36653_5_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram87_left.bind (run row36653Orientation.signs 8 0x853053a8a3425380531042103210a28540834380318081508210))).map Grid.toRows)
private def box36653_5_gram88_run0 : Option (Grid 11) := box36653_5_gram88_run0Rows.map Grid.ofRows
private theorem box36653_5_gram88_run0_eq : (box36653_5_gram87_left.bind (run row36653Orientation.signs 8 0x853053a8a3425380531042103210a28540834380318081508210)) = box36653_5_gram88_run0 := by decide +kernel

private def box36653_5_gram88_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram88_run0.bind (run row36653Orientation.signs 5 0x853053a8a34253805310))).map Grid.toRows)
private def box36653_5_gram88_run8 : Option (Grid 11) := box36653_5_gram88_run8Rows.map Grid.ofRows
private theorem box36653_5_gram88_run8_eq : (box36653_5_gram88_run0.bind (run row36653Orientation.signs 5 0x853053a8a34253805310)) = box36653_5_gram88_run8 := by decide +kernel

private theorem box36653_5_gram88_run : box36653_5_gram87_left.bind (run row36653Orientation.signs 13 0x853053a8a3425380531042103210a28540834380318081508210) = box36653_5_gram88_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x853053a8a3425380531042103210a28540834380318081508210 box36653_5_gram88_run0_eq (box36653_5_gram88_run8_eq)

def box36653_5_gram88 : Tree 11 := .close 13 0x853053a8a3425380531042103210a28540834380318081508210
private theorem box36653_5_gram88_checked : box36653_5_gram88.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram87_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram88_run (by decide +kernel)

private def box36653_5_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram87_right.bind (run row36653Orientation.signs 8 0x53a8a34243805360531042103210a285608340833180815081308210))).map Grid.toRows)
private def box36653_5_gram89_run0 : Option (Grid 11) := box36653_5_gram89_run0Rows.map Grid.ofRows
private theorem box36653_5_gram89_run0_eq : (box36653_5_gram87_right.bind (run row36653Orientation.signs 8 0x53a8a34243805360531042103210a285608340833180815081308210)) = box36653_5_gram89_run0 := by decide +kernel

private def box36653_5_gram89_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram89_run0.bind (run row36653Orientation.signs 6 0x53a8a3424380536053104210))).map Grid.toRows)
private def box36653_5_gram89_run8 : Option (Grid 11) := box36653_5_gram89_run8Rows.map Grid.ofRows
private theorem box36653_5_gram89_run8_eq : (box36653_5_gram89_run0.bind (run row36653Orientation.signs 6 0x53a8a3424380536053104210)) = box36653_5_gram89_run8 := by decide +kernel

private theorem box36653_5_gram89_run : box36653_5_gram87_right.bind (run row36653Orientation.signs 14 0x53a8a34243805360531042103210a285608340833180815081308210) = box36653_5_gram89_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x53a8a34243805360531042103210a285608340833180815081308210 box36653_5_gram89_run0_eq (box36653_5_gram89_run8_eq)

def box36653_5_gram89 : Tree 11 := .close 14 0x53a8a34243805360531042103210a285608340833180815081308210
private theorem box36653_5_gram89_checked : box36653_5_gram89.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram87_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram89_run (by decide +kernel)

def box36653_5_gram87 : Tree 11 := .split 1 0x2150 0 8 (171261116067000) box36653_5_gram88 box36653_5_gram89
private theorem box36653_5_gram87_checked : box36653_5_gram87.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram86_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram87_run box36653_5_gram87_left_eq box36653_5_gram87_right_eq box36653_5_gram88_checked box36653_5_gram89_checked

private def box36653_5_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram86_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_5_gram90_run0 : Option (Grid 11) := box36653_5_gram90_run0Rows.map Grid.ofRows
private theorem box36653_5_gram90_run0_eq : (box36653_5_gram86_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_5_gram90_run0 := by decide +kernel

private theorem box36653_5_gram90_run : box36653_5_gram86_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_5_gram90_run0 :=
  box36653_5_gram90_run0_eq

private def box36653_5_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram90_run0 0 0 0 8 (171261116067000) false).map Grid.toRows)
private def box36653_5_gram90_left : Option (Grid 11) := box36653_5_gram90_leftRows.map Grid.ofRows
private theorem box36653_5_gram90_left_eq : splitChild? row36653Orientation.signs box36653_5_gram90_run0 0 0 0 8 (171261116067000) false = box36653_5_gram90_left := by decide +kernel

private def box36653_5_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram90_run0 0 0 0 8 (171261116067000) true).map Grid.toRows)
private def box36653_5_gram90_right : Option (Grid 11) := box36653_5_gram90_rightRows.map Grid.ofRows
private theorem box36653_5_gram90_right_eq : splitChild? row36653Orientation.signs box36653_5_gram90_run0 0 0 0 8 (171261116067000) true = box36653_5_gram90_right := by decide +kernel

private def box36653_5_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram90_left.bind (run row36653Orientation.signs 8 0x53a8a38443804083531042104380318081508210))).map Grid.toRows)
private def box36653_5_gram91_run0 : Option (Grid 11) := box36653_5_gram91_run0Rows.map Grid.ofRows
private theorem box36653_5_gram91_run0_eq : (box36653_5_gram90_left.bind (run row36653Orientation.signs 8 0x53a8a38443804083531042104380318081508210)) = box36653_5_gram91_run0 := by decide +kernel

private def box36653_5_gram91_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram91_run0.bind (run row36653Orientation.signs 2 0x53a8a384))).map Grid.toRows)
private def box36653_5_gram91_run8 : Option (Grid 11) := box36653_5_gram91_run8Rows.map Grid.ofRows
private theorem box36653_5_gram91_run8_eq : (box36653_5_gram91_run0.bind (run row36653Orientation.signs 2 0x53a8a384)) = box36653_5_gram91_run8 := by decide +kernel

private theorem box36653_5_gram91_run : box36653_5_gram90_left.bind (run row36653Orientation.signs 10 0x53a8a38443804083531042104380318081508210) = box36653_5_gram91_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x53a8a38443804083531042104380318081508210 box36653_5_gram91_run0_eq (box36653_5_gram91_run8_eq)

private def box36653_5_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram91_run8 0 0 5 8 (-120189499548354) false).map Grid.toRows)
private def box36653_5_gram91_left : Option (Grid 11) := box36653_5_gram91_leftRows.map Grid.ofRows
private theorem box36653_5_gram91_left_eq : splitChild? row36653Orientation.signs box36653_5_gram91_run8 0 0 5 8 (-120189499548354) false = box36653_5_gram91_left := by decide +kernel

private def box36653_5_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram91_run8 0 0 5 8 (-120189499548354) true).map Grid.toRows)
private def box36653_5_gram91_right : Option (Grid 11) := box36653_5_gram91_rightRows.map Grid.ofRows
private theorem box36653_5_gram91_right_eq : splitChild? row36653Orientation.signs box36653_5_gram91_run8 0 0 5 8 (-120189499548354) true = box36653_5_gram91_right := by decide +kernel

private def box36653_5_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram91_left.bind (run row36653Orientation.signs 8 0x53603260605253a8a285658231808150))).map Grid.toRows)
private def box36653_5_gram92_run0 : Option (Grid 11) := box36653_5_gram92_run0Rows.map Grid.ofRows
private theorem box36653_5_gram92_run0_eq : (box36653_5_gram91_left.bind (run row36653Orientation.signs 8 0x53603260605253a8a285658231808150)) = box36653_5_gram92_run0 := by decide +kernel

private theorem box36653_5_gram92_run : box36653_5_gram91_left.bind (run row36653Orientation.signs 8 0x53603260605253a8a285658231808150) = box36653_5_gram92_run0 :=
  box36653_5_gram92_run0_eq

private def box36653_5_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram92_run0 0 0 0 5 (81885787159368) false).map Grid.toRows)
private def box36653_5_gram92_left : Option (Grid 11) := box36653_5_gram92_leftRows.map Grid.ofRows
private theorem box36653_5_gram92_left_eq : splitChild? row36653Orientation.signs box36653_5_gram92_run0 0 0 0 5 (81885787159368) false = box36653_5_gram92_left := by decide +kernel

private def box36653_5_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram92_run0 0 0 0 5 (81885787159368) true).map Grid.toRows)
private def box36653_5_gram92_right : Option (Grid 11) := box36653_5_gram92_rightRows.map Grid.ofRows
private theorem box36653_5_gram92_right_eq : splitChild? row36653Orientation.signs box36653_5_gram92_run0 0 0 0 5 (81885787159368) true = box36653_5_gram92_right := by decide +kernel

private def box36653_5_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram92_left.bind (run row36653Orientation.signs 6 0x53a8a3424231538031502150))).map Grid.toRows)
private def box36653_5_gram93_run0 : Option (Grid 11) := box36653_5_gram93_run0Rows.map Grid.ofRows
private theorem box36653_5_gram93_run0_eq : (box36653_5_gram92_left.bind (run row36653Orientation.signs 6 0x53a8a3424231538031502150)) = box36653_5_gram93_run0 := by decide +kernel

private theorem box36653_5_gram93_run : box36653_5_gram92_left.bind (run row36653Orientation.signs 6 0x53a8a3424231538031502150) = box36653_5_gram93_run0 :=
  box36653_5_gram93_run0_eq

def box36653_5_gram93 : Tree 11 := .close 6 0x53a8a3424231538031502150
private theorem box36653_5_gram93_checked : box36653_5_gram93.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram92_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram93_run (by decide +kernel)

private def box36653_5_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram92_right.bind (run row36653Orientation.signs 8 0x30a880a5a385a085a054a0835431a321315053a8a15440515431a3215380315021505410))).map Grid.toRows)
private def box36653_5_gram94_run0 : Option (Grid 11) := box36653_5_gram94_run0Rows.map Grid.ofRows
private theorem box36653_5_gram94_run0_eq : (box36653_5_gram92_right.bind (run row36653Orientation.signs 8 0x30a880a5a385a085a054a0835431a321315053a8a15440515431a3215380315021505410)) = box36653_5_gram94_run0 := by decide +kernel

private def box36653_5_gram94_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram94_run0.bind (run row36653Orientation.signs 8 0x30a880a5a385a085a054a0835431a321315053a8))).map Grid.toRows)
private def box36653_5_gram94_run8 : Option (Grid 11) := box36653_5_gram94_run8Rows.map Grid.ofRows
private theorem box36653_5_gram94_run8_eq : (box36653_5_gram94_run0.bind (run row36653Orientation.signs 8 0x30a880a5a385a085a054a0835431a321315053a8)) = box36653_5_gram94_run8 := by decide +kernel

private def box36653_5_gram94_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram94_run8.bind (run row36653Orientation.signs 2 0x30a880a5))).map Grid.toRows)
private def box36653_5_gram94_run16 : Option (Grid 11) := box36653_5_gram94_run16Rows.map Grid.ofRows
private theorem box36653_5_gram94_run16_eq : (box36653_5_gram94_run8.bind (run row36653Orientation.signs 2 0x30a880a5)) = box36653_5_gram94_run16 := by decide +kernel

private theorem box36653_5_gram94_run : box36653_5_gram92_right.bind (run row36653Orientation.signs 18 0x30a880a5a385a085a054a0835431a321315053a8a15440515431a3215380315021505410) = box36653_5_gram94_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0x30a880a5a385a085a054a0835431a321315053a8a15440515431a3215380315021505410 box36653_5_gram94_run0_eq (run_from_eq row36653Orientation.signs 8 2 0x30a880a5a385a085a054a0835431a321315053a8 box36653_5_gram94_run8_eq (box36653_5_gram94_run16_eq))

def box36653_5_gram94 : Tree 11 := .close 18 0x30a880a5a385a085a054a0835431a321315053a8a15440515431a3215380315021505410
private theorem box36653_5_gram94_checked : box36653_5_gram94.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram92_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram94_run (by decide +kernel)

def box36653_5_gram92 : Tree 11 := .split 8 0x53603260605253a8a285658231808150 0 5 (81885787159368) box36653_5_gram93 box36653_5_gram94
private theorem box36653_5_gram92_checked : box36653_5_gram92.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram91_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram92_run box36653_5_gram92_left_eq box36653_5_gram92_right_eq box36653_5_gram93_checked box36653_5_gram94_checked

private def box36653_5_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram91_right.bind (run row36653Orientation.signs 4 0x835053a850835380))).map Grid.toRows)
private def box36653_5_gram95_run0 : Option (Grid 11) := box36653_5_gram95_run0Rows.map Grid.ofRows
private theorem box36653_5_gram95_run0_eq : (box36653_5_gram91_right.bind (run row36653Orientation.signs 4 0x835053a850835380)) = box36653_5_gram95_run0 := by decide +kernel

private theorem box36653_5_gram95_run : box36653_5_gram91_right.bind (run row36653Orientation.signs 4 0x835053a850835380) = box36653_5_gram95_run0 :=
  box36653_5_gram95_run0_eq

def box36653_5_gram95 : Tree 11 := .close 4 0x835053a850835380
private theorem box36653_5_gram95_checked : box36653_5_gram95.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram91_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram95_run (by decide +kernel)

def box36653_5_gram91 : Tree 11 := .split 10 0x53a8a38443804083531042104380318081508210 5 8 (-120189499548354) box36653_5_gram92 box36653_5_gram95
private theorem box36653_5_gram91_checked : box36653_5_gram91.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram90_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram91_run box36653_5_gram91_left_eq box36653_5_gram91_right_eq box36653_5_gram92_checked box36653_5_gram95_checked

private def box36653_5_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram90_right.bind (run row36653Orientation.signs 8 0x53a8a3545360635053a8a3424380536032605410531042104286a285608340836580438031808210))).map Grid.toRows)
private def box36653_5_gram96_run0 : Option (Grid 11) := box36653_5_gram96_run0Rows.map Grid.ofRows
private theorem box36653_5_gram96_run0_eq : (box36653_5_gram90_right.bind (run row36653Orientation.signs 8 0x53a8a3545360635053a8a3424380536032605410531042104286a285608340836580438031808210)) = box36653_5_gram96_run0 := by decide +kernel

private def box36653_5_gram96_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram96_run0.bind (run row36653Orientation.signs 8 0x53a8a3545360635053a8a342438053603260541053104210))).map Grid.toRows)
private def box36653_5_gram96_run8 : Option (Grid 11) := box36653_5_gram96_run8Rows.map Grid.ofRows
private theorem box36653_5_gram96_run8_eq : (box36653_5_gram96_run0.bind (run row36653Orientation.signs 8 0x53a8a3545360635053a8a342438053603260541053104210)) = box36653_5_gram96_run8 := by decide +kernel

private def box36653_5_gram96_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram96_run8.bind (run row36653Orientation.signs 4 0x53a8a35453606350))).map Grid.toRows)
private def box36653_5_gram96_run16 : Option (Grid 11) := box36653_5_gram96_run16Rows.map Grid.ofRows
private theorem box36653_5_gram96_run16_eq : (box36653_5_gram96_run8.bind (run row36653Orientation.signs 4 0x53a8a35453606350)) = box36653_5_gram96_run16 := by decide +kernel

private theorem box36653_5_gram96_run : box36653_5_gram90_right.bind (run row36653Orientation.signs 20 0x53a8a3545360635053a8a3424380536032605410531042104286a285608340836580438031808210) = box36653_5_gram96_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x53a8a3545360635053a8a3424380536032605410531042104286a285608340836580438031808210 box36653_5_gram96_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x53a8a3545360635053a8a342438053603260541053104210 box36653_5_gram96_run8_eq (box36653_5_gram96_run16_eq))

def box36653_5_gram96 : Tree 11 := .close 20 0x53a8a3545360635053a8a3424380536032605410531042104286a285608340836580438031808210
private theorem box36653_5_gram96_checked : box36653_5_gram96.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram90_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram96_run (by decide +kernel)

def box36653_5_gram90 : Tree 11 := .split 1 0x2150 0 8 (171261116067000) box36653_5_gram91 box36653_5_gram96
private theorem box36653_5_gram90_checked : box36653_5_gram90.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram86_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram90_run box36653_5_gram90_left_eq box36653_5_gram90_right_eq box36653_5_gram91_checked box36653_5_gram96_checked

def box36653_5_gram86 : Tree 11 := .split 0 0x0 0 5 (69117883029706) box36653_5_gram87 box36653_5_gram90
private theorem box36653_5_gram86_checked : box36653_5_gram86.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram78_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram86_run box36653_5_gram86_left_eq box36653_5_gram86_right_eq box36653_5_gram87_checked box36653_5_gram90_checked

def box36653_5_gram78 : Tree 11 := .split 4 0x6083408381308210 5 8 (-145725307807677) box36653_5_gram79 box36653_5_gram86
private theorem box36653_5_gram78_checked : box36653_5_gram78.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram52_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram78_run box36653_5_gram78_left_eq box36653_5_gram78_right_eq box36653_5_gram79_checked box36653_5_gram86_checked

def box36653_5_gram52 : Tree 11 := .split 1 0x2150 0 8 (145725307807677) box36653_5_gram53 box36653_5_gram78
private theorem box36653_5_gram52_checked : box36653_5_gram52.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram44_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram52_run box36653_5_gram52_left_eq box36653_5_gram52_right_eq box36653_5_gram53_checked box36653_5_gram78_checked

def box36653_5_gram44 : Tree 11 := .split 0 0x0 0 5 (43582074770383) box36653_5_gram45 box36653_5_gram52
private theorem box36653_5_gram44_checked : box36653_5_gram44.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram43_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram44_run box36653_5_gram44_left_eq box36653_5_gram44_right_eq box36653_5_gram45_checked box36653_5_gram52_checked

private def box36653_5_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram43_right.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_5_gram97_run0 : Option (Grid 11) := box36653_5_gram97_run0Rows.map Grid.ofRows
private theorem box36653_5_gram97_run0_eq : (box36653_5_gram43_right.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_5_gram97_run0 := by decide +kernel

private theorem box36653_5_gram97_run : box36653_5_gram43_right.bind (run row36653Orientation.signs 1 0x53a8) = box36653_5_gram97_run0 :=
  box36653_5_gram97_run0_eq

private def box36653_5_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram97_run0 0 0 0 5 (43582074770383) false).map Grid.toRows)
private def box36653_5_gram97_left : Option (Grid 11) := box36653_5_gram97_leftRows.map Grid.ofRows
private theorem box36653_5_gram97_left_eq : splitChild? row36653Orientation.signs box36653_5_gram97_run0 0 0 0 5 (43582074770383) false = box36653_5_gram97_left := by decide +kernel

private def box36653_5_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram97_run0 0 0 0 5 (43582074770383) true).map Grid.toRows)
private def box36653_5_gram97_right : Option (Grid 11) := box36653_5_gram97_rightRows.map Grid.ofRows
private theorem box36653_5_gram97_right_eq : splitChild? row36653Orientation.signs box36653_5_gram97_run0 0 0 0 5 (43582074770383) true = box36653_5_gram97_right := by decide +kernel

private def box36653_5_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram97_left.bind (run row36653Orientation.signs 6 0x502121505310312050212150))).map Grid.toRows)
private def box36653_5_gram98_run0 : Option (Grid 11) := box36653_5_gram98_run0Rows.map Grid.ofRows
private theorem box36653_5_gram98_run0_eq : (box36653_5_gram97_left.bind (run row36653Orientation.signs 6 0x502121505310312050212150)) = box36653_5_gram98_run0 := by decide +kernel

private theorem box36653_5_gram98_run : box36653_5_gram97_left.bind (run row36653Orientation.signs 6 0x502121505310312050212150) = box36653_5_gram98_run0 :=
  box36653_5_gram98_run0_eq

private def box36653_5_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram98_run0 0 0 0 8 (145725307807677) false).map Grid.toRows)
private def box36653_5_gram98_left : Option (Grid 11) := box36653_5_gram98_leftRows.map Grid.ofRows
private theorem box36653_5_gram98_left_eq : splitChild? row36653Orientation.signs box36653_5_gram98_run0 0 0 0 8 (145725307807677) false = box36653_5_gram98_left := by decide +kernel

private def box36653_5_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram98_run0 0 0 0 8 (145725307807677) true).map Grid.toRows)
private def box36653_5_gram98_right : Option (Grid 11) := box36653_5_gram98_rightRows.map Grid.ofRows
private theorem box36653_5_gram98_right_eq : splitChild? row36653Orientation.signs box36653_5_gram98_run0 0 0 0 8 (145725307807677) true = box36653_5_gram98_right := by decide +kernel

private def box36653_5_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram98_left.bind (run row36653Orientation.signs 6 0x853053a8853053a885305380))).map Grid.toRows)
private def box36653_5_gram99_run0 : Option (Grid 11) := box36653_5_gram99_run0Rows.map Grid.ofRows
private theorem box36653_5_gram99_run0_eq : (box36653_5_gram98_left.bind (run row36653Orientation.signs 6 0x853053a8853053a885305380)) = box36653_5_gram99_run0 := by decide +kernel

private theorem box36653_5_gram99_run : box36653_5_gram98_left.bind (run row36653Orientation.signs 6 0x853053a8853053a885305380) = box36653_5_gram99_run0 :=
  box36653_5_gram99_run0_eq

def box36653_5_gram99 : Tree 11 := .close 6 0x853053a8853053a885305380
private theorem box36653_5_gram99_checked : box36653_5_gram99.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram98_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram99_run (by decide +kernel)

private def box36653_5_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram98_right.bind (run row36653Orientation.signs 7 0x4380321040833180815253808250))).map Grid.toRows)
private def box36653_5_gram100_run0 : Option (Grid 11) := box36653_5_gram100_run0Rows.map Grid.ofRows
private theorem box36653_5_gram100_run0_eq : (box36653_5_gram98_right.bind (run row36653Orientation.signs 7 0x4380321040833180815253808250)) = box36653_5_gram100_run0 := by decide +kernel

private theorem box36653_5_gram100_run : box36653_5_gram98_right.bind (run row36653Orientation.signs 7 0x4380321040833180815253808250) = box36653_5_gram100_run0 :=
  box36653_5_gram100_run0_eq

private def box36653_5_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram100_run0 0 0 5 8 (-43582074770383) false).map Grid.toRows)
private def box36653_5_gram100_left : Option (Grid 11) := box36653_5_gram100_leftRows.map Grid.ofRows
private theorem box36653_5_gram100_left_eq : splitChild? row36653Orientation.signs box36653_5_gram100_run0 0 0 5 8 (-43582074770383) false = box36653_5_gram100_left := by decide +kernel

private def box36653_5_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram100_run0 0 0 5 8 (-43582074770383) true).map Grid.toRows)
private def box36653_5_gram100_right : Option (Grid 11) := box36653_5_gram100_rightRows.map Grid.ofRows
private theorem box36653_5_gram100_right_eq : splitChild? row36653Orientation.signs box36653_5_gram100_run0 0 0 5 8 (-43582074770383) true = box36653_5_gram100_right := by decide +kernel

private def box36653_5_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram100_left.bind (run row36653Orientation.signs 4 0x53a8a38553808530))).map Grid.toRows)
private def box36653_5_gram101_run0 : Option (Grid 11) := box36653_5_gram101_run0Rows.map Grid.ofRows
private theorem box36653_5_gram101_run0_eq : (box36653_5_gram100_left.bind (run row36653Orientation.signs 4 0x53a8a38553808530)) = box36653_5_gram101_run0 := by decide +kernel

private theorem box36653_5_gram101_run : box36653_5_gram100_left.bind (run row36653Orientation.signs 4 0x53a8a38553808530) = box36653_5_gram101_run0 :=
  box36653_5_gram101_run0_eq

def box36653_5_gram101 : Tree 11 := .close 4 0x53a8a38553808530
private theorem box36653_5_gram101_checked : box36653_5_gram101.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram100_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram101_run (by decide +kernel)

private def box36653_5_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram100_right.bind (run row36653Orientation.signs 8 0x3120321032863184438281524251548082508530))).map Grid.toRows)
private def box36653_5_gram102_run0 : Option (Grid 11) := box36653_5_gram102_run0Rows.map Grid.ofRows
private theorem box36653_5_gram102_run0_eq : (box36653_5_gram100_right.bind (run row36653Orientation.signs 8 0x3120321032863184438281524251548082508530)) = box36653_5_gram102_run0 := by decide +kernel

private def box36653_5_gram102_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram102_run0.bind (run row36653Orientation.signs 2 0x31203210))).map Grid.toRows)
private def box36653_5_gram102_run8 : Option (Grid 11) := box36653_5_gram102_run8Rows.map Grid.ofRows
private theorem box36653_5_gram102_run8_eq : (box36653_5_gram102_run0.bind (run row36653Orientation.signs 2 0x31203210)) = box36653_5_gram102_run8 := by decide +kernel

private theorem box36653_5_gram102_run : box36653_5_gram100_right.bind (run row36653Orientation.signs 10 0x3120321032863184438281524251548082508530) = box36653_5_gram102_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x3120321032863184438281524251548082508530 box36653_5_gram102_run0_eq (box36653_5_gram102_run8_eq)

def box36653_5_gram102 : Tree 11 := .close 10 0x3120321032863184438281524251548082508530
private theorem box36653_5_gram102_checked : box36653_5_gram102.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram100_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram102_run (by decide +kernel)

def box36653_5_gram100 : Tree 11 := .split 7 0x4380321040833180815253808250 5 8 (-43582074770383) box36653_5_gram101 box36653_5_gram102
private theorem box36653_5_gram100_checked : box36653_5_gram100.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram98_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram100_run box36653_5_gram100_left_eq box36653_5_gram100_right_eq box36653_5_gram101_checked box36653_5_gram102_checked

def box36653_5_gram98 : Tree 11 := .split 6 0x502121505310312050212150 0 8 (145725307807677) box36653_5_gram99 box36653_5_gram100
private theorem box36653_5_gram98_checked : box36653_5_gram98.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram97_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram98_run box36653_5_gram98_left_eq box36653_5_gram98_right_eq box36653_5_gram99_checked box36653_5_gram100_checked

private def box36653_5_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram97_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_5_gram103_run0 : Option (Grid 11) := box36653_5_gram103_run0Rows.map Grid.ofRows
private theorem box36653_5_gram103_run0_eq : (box36653_5_gram97_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_5_gram103_run0 := by decide +kernel

private theorem box36653_5_gram103_run : box36653_5_gram97_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_5_gram103_run0 :=
  box36653_5_gram103_run0_eq

private def box36653_5_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram103_run0 0 0 0 8 (145725307807677) false).map Grid.toRows)
private def box36653_5_gram103_left : Option (Grid 11) := box36653_5_gram103_leftRows.map Grid.ofRows
private theorem box36653_5_gram103_left_eq : splitChild? row36653Orientation.signs box36653_5_gram103_run0 0 0 0 8 (145725307807677) false = box36653_5_gram103_left := by decide +kernel

private def box36653_5_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram103_run0 0 0 0 8 (145725307807677) true).map Grid.toRows)
private def box36653_5_gram103_right : Option (Grid 11) := box36653_5_gram103_rightRows.map Grid.ofRows
private theorem box36653_5_gram103_right_eq : splitChild? row36653Orientation.signs box36653_5_gram103_run0 0 0 0 8 (145725307807677) true = box36653_5_gram103_right := by decide +kernel

private theorem box36653_5_gram104_run : box36653_5_gram103_left.bind (run row36653Orientation.signs 0 0x0) = box36653_5_gram103_left :=
  run_from_zero row36653Orientation.signs 0 box36653_5_gram103_left

private def box36653_5_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram103_left 0 0 5 8 (-43582074770383) false).map Grid.toRows)
private def box36653_5_gram104_left : Option (Grid 11) := box36653_5_gram104_leftRows.map Grid.ofRows
private theorem box36653_5_gram104_left_eq : splitChild? row36653Orientation.signs box36653_5_gram103_left 0 0 5 8 (-43582074770383) false = box36653_5_gram104_left := by decide +kernel

private def box36653_5_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram103_left 0 0 5 8 (-43582074770383) true).map Grid.toRows)
private def box36653_5_gram104_right : Option (Grid 11) := box36653_5_gram104_rightRows.map Grid.ofRows
private theorem box36653_5_gram104_right_eq : splitChild? row36653Orientation.signs box36653_5_gram103_left 0 0 5 8 (-43582074770383) true = box36653_5_gram104_right := by decide +kernel

private def box36653_5_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram104_left.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_5_gram105_run0 : Option (Grid 11) := box36653_5_gram105_run0Rows.map Grid.ofRows
private theorem box36653_5_gram105_run0_eq : (box36653_5_gram104_left.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_5_gram105_run0 := by decide +kernel

private theorem box36653_5_gram105_run : box36653_5_gram104_left.bind (run row36653Orientation.signs 1 0x53a8) = box36653_5_gram105_run0 :=
  box36653_5_gram105_run0_eq

private def box36653_5_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram105_run0 0 0 0 5 (69117883029706) false).map Grid.toRows)
private def box36653_5_gram105_left : Option (Grid 11) := box36653_5_gram105_leftRows.map Grid.ofRows
private theorem box36653_5_gram105_left_eq : splitChild? row36653Orientation.signs box36653_5_gram105_run0 0 0 0 5 (69117883029706) false = box36653_5_gram105_left := by decide +kernel

private def box36653_5_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram105_run0 0 0 0 5 (69117883029706) true).map Grid.toRows)
private def box36653_5_gram105_right : Option (Grid 11) := box36653_5_gram105_rightRows.map Grid.ofRows
private theorem box36653_5_gram105_right_eq : splitChild? row36653Orientation.signs box36653_5_gram105_run0 0 0 0 5 (69117883029706) true = box36653_5_gram105_right := by decide +kernel

private def box36653_5_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram105_left.bind (run row36653Orientation.signs 8 0x5380853053a85083805385305320321053a83180215085305320))).map Grid.toRows)
private def box36653_5_gram106_run0 : Option (Grid 11) := box36653_5_gram106_run0Rows.map Grid.ofRows
private theorem box36653_5_gram106_run0_eq : (box36653_5_gram105_left.bind (run row36653Orientation.signs 8 0x5380853053a85083805385305320321053a83180215085305320)) = box36653_5_gram106_run0 := by decide +kernel

private def box36653_5_gram106_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram106_run0.bind (run row36653Orientation.signs 5 0x5380853053a850838053))).map Grid.toRows)
private def box36653_5_gram106_run8 : Option (Grid 11) := box36653_5_gram106_run8Rows.map Grid.ofRows
private theorem box36653_5_gram106_run8_eq : (box36653_5_gram106_run0.bind (run row36653Orientation.signs 5 0x5380853053a850838053)) = box36653_5_gram106_run8 := by decide +kernel

private theorem box36653_5_gram106_run : box36653_5_gram105_left.bind (run row36653Orientation.signs 13 0x5380853053a85083805385305320321053a83180215085305320) = box36653_5_gram106_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x5380853053a85083805385305320321053a83180215085305320 box36653_5_gram106_run0_eq (box36653_5_gram106_run8_eq)

def box36653_5_gram106 : Tree 11 := .close 13 0x5380853053a85083805385305320321053a83180215085305320
private theorem box36653_5_gram106_checked : box36653_5_gram106.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram105_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram106_run (by decide +kernel)

private theorem box36653_5_gram107_run : box36653_5_gram105_right.bind (run row36653Orientation.signs 0 0x0) = box36653_5_gram105_right :=
  run_from_zero row36653Orientation.signs 0 box36653_5_gram105_right

private def box36653_5_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram105_right 0 0 0 8 (120189499548353) false).map Grid.toRows)
private def box36653_5_gram107_left : Option (Grid 11) := box36653_5_gram107_leftRows.map Grid.ofRows
private theorem box36653_5_gram107_left_eq : splitChild? row36653Orientation.signs box36653_5_gram105_right 0 0 0 8 (120189499548353) false = box36653_5_gram107_left := by decide +kernel

private def box36653_5_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram105_right 0 0 0 8 (120189499548353) true).map Grid.toRows)
private def box36653_5_gram107_right : Option (Grid 11) := box36653_5_gram107_rightRows.map Grid.ofRows
private theorem box36653_5_gram107_right_eq : splitChild? row36653Orientation.signs box36653_5_gram105_right 0 0 0 8 (120189499548353) true = box36653_5_gram107_right := by decide +kernel

private def box36653_5_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram107_left.bind (run row36653Orientation.signs 6 0x853053a8a385538053103180))).map Grid.toRows)
private def box36653_5_gram108_run0 : Option (Grid 11) := box36653_5_gram108_run0Rows.map Grid.ofRows
private theorem box36653_5_gram108_run0_eq : (box36653_5_gram107_left.bind (run row36653Orientation.signs 6 0x853053a8a385538053103180)) = box36653_5_gram108_run0 := by decide +kernel

private theorem box36653_5_gram108_run : box36653_5_gram107_left.bind (run row36653Orientation.signs 6 0x853053a8a385538053103180) = box36653_5_gram108_run0 :=
  box36653_5_gram108_run0_eq

def box36653_5_gram108 : Tree 11 := .close 6 0x853053a8a385538053103180
private theorem box36653_5_gram108_checked : box36653_5_gram108.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram107_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram108_run (by decide +kernel)

private def box36653_5_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram107_right.bind (run row36653Orientation.signs 4 0x8053538053103180))).map Grid.toRows)
private def box36653_5_gram109_run0 : Option (Grid 11) := box36653_5_gram109_run0Rows.map Grid.ofRows
private theorem box36653_5_gram109_run0_eq : (box36653_5_gram107_right.bind (run row36653Orientation.signs 4 0x8053538053103180)) = box36653_5_gram109_run0 := by decide +kernel

private theorem box36653_5_gram109_run : box36653_5_gram107_right.bind (run row36653Orientation.signs 4 0x8053538053103180) = box36653_5_gram109_run0 :=
  box36653_5_gram109_run0_eq

def box36653_5_gram109 : Tree 11 := .close 4 0x8053538053103180
private theorem box36653_5_gram109_checked : box36653_5_gram109.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram107_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram109_run (by decide +kernel)

def box36653_5_gram107 : Tree 11 := .split 0 0x0 0 8 (120189499548353) box36653_5_gram108 box36653_5_gram109
private theorem box36653_5_gram107_checked : box36653_5_gram107.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram105_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram107_run box36653_5_gram107_left_eq box36653_5_gram107_right_eq box36653_5_gram108_checked box36653_5_gram109_checked

def box36653_5_gram105 : Tree 11 := .split 1 0x53a8 0 5 (69117883029706) box36653_5_gram106 box36653_5_gram107
private theorem box36653_5_gram105_checked : box36653_5_gram105.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram104_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram105_run box36653_5_gram105_left_eq box36653_5_gram105_right_eq box36653_5_gram106_checked box36653_5_gram107_checked

private def box36653_5_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram104_right.bind (run row36653Orientation.signs 8 0x5320a0524051548053a8a28540515480))).map Grid.toRows)
private def box36653_5_gram110_run0 : Option (Grid 11) := box36653_5_gram110_run0Rows.map Grid.ofRows
private theorem box36653_5_gram110_run0_eq : (box36653_5_gram104_right.bind (run row36653Orientation.signs 8 0x5320a0524051548053a8a28540515480)) = box36653_5_gram110_run0 := by decide +kernel

private theorem box36653_5_gram110_run : box36653_5_gram104_right.bind (run row36653Orientation.signs 8 0x5320a0524051548053a8a28540515480) = box36653_5_gram110_run0 :=
  box36653_5_gram110_run0_eq

private def box36653_5_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram110_run0 0 0 0 8 (120189499548353) false).map Grid.toRows)
private def box36653_5_gram110_left : Option (Grid 11) := box36653_5_gram110_leftRows.map Grid.ofRows
private theorem box36653_5_gram110_left_eq : splitChild? row36653Orientation.signs box36653_5_gram110_run0 0 0 0 8 (120189499548353) false = box36653_5_gram110_left := by decide +kernel

private def box36653_5_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram110_run0 0 0 0 8 (120189499548353) true).map Grid.toRows)
private def box36653_5_gram110_right : Option (Grid 11) := box36653_5_gram110_rightRows.map Grid.ofRows
private theorem box36653_5_gram110_right_eq : splitChild? row36653Orientation.signs box36653_5_gram110_run0 0 0 0 8 (120189499548353) true = box36653_5_gram110_right := by decide +kernel

private def box36653_5_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram110_left.bind (run row36653Orientation.signs 8 0xa051a15050a4a054a08354a1a340a154a083405154804380))).map Grid.toRows)
private def box36653_5_gram111_run0 : Option (Grid 11) := box36653_5_gram111_run0Rows.map Grid.ofRows
private theorem box36653_5_gram111_run0_eq : (box36653_5_gram110_left.bind (run row36653Orientation.signs 8 0xa051a15050a4a054a08354a1a340a154a083405154804380)) = box36653_5_gram111_run0 := by decide +kernel

private def box36653_5_gram111_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram111_run0.bind (run row36653Orientation.signs 4 0xa051a15050a4a054))).map Grid.toRows)
private def box36653_5_gram111_run8 : Option (Grid 11) := box36653_5_gram111_run8Rows.map Grid.ofRows
private theorem box36653_5_gram111_run8_eq : (box36653_5_gram111_run0.bind (run row36653Orientation.signs 4 0xa051a15050a4a054)) = box36653_5_gram111_run8 := by decide +kernel

private theorem box36653_5_gram111_run : box36653_5_gram110_left.bind (run row36653Orientation.signs 12 0xa051a15050a4a054a08354a1a340a154a083405154804380) = box36653_5_gram111_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0xa051a15050a4a054a08354a1a340a154a083405154804380 box36653_5_gram111_run0_eq (box36653_5_gram111_run8_eq)

def box36653_5_gram111 : Tree 11 := .close 12 0xa051a15050a4a054a08354a1a340a154a083405154804380
private theorem box36653_5_gram111_checked : box36653_5_gram111.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram110_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram111_run (by decide +kernel)

private def box36653_5_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram110_right.bind (run row36653Orientation.signs 8 0xa051504154a0a150a14040a5a184a083405154808150a38550834083815253808250))).map Grid.toRows)
private def box36653_5_gram112_run0 : Option (Grid 11) := box36653_5_gram112_run0Rows.map Grid.ofRows
private theorem box36653_5_gram112_run0_eq : (box36653_5_gram110_right.bind (run row36653Orientation.signs 8 0xa051504154a0a150a14040a5a184a083405154808150a38550834083815253808250)) = box36653_5_gram112_run0 := by decide +kernel

private def box36653_5_gram112_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram112_run0.bind (run row36653Orientation.signs 8 0xa051504154a0a150a14040a5a184a0834051))).map Grid.toRows)
private def box36653_5_gram112_run8 : Option (Grid 11) := box36653_5_gram112_run8Rows.map Grid.ofRows
private theorem box36653_5_gram112_run8_eq : (box36653_5_gram112_run0.bind (run row36653Orientation.signs 8 0xa051504154a0a150a14040a5a184a0834051)) = box36653_5_gram112_run8 := by decide +kernel

private def box36653_5_gram112_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram112_run8.bind (run row36653Orientation.signs 1 0xa051))).map Grid.toRows)
private def box36653_5_gram112_run16 : Option (Grid 11) := box36653_5_gram112_run16Rows.map Grid.ofRows
private theorem box36653_5_gram112_run16_eq : (box36653_5_gram112_run8.bind (run row36653Orientation.signs 1 0xa051)) = box36653_5_gram112_run16 := by decide +kernel

private theorem box36653_5_gram112_run : box36653_5_gram110_right.bind (run row36653Orientation.signs 17 0xa051504154a0a150a14040a5a184a083405154808150a38550834083815253808250) = box36653_5_gram112_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0xa051504154a0a150a14040a5a184a083405154808150a38550834083815253808250 box36653_5_gram112_run0_eq (run_from_eq row36653Orientation.signs 8 1 0xa051504154a0a150a14040a5a184a0834051 box36653_5_gram112_run8_eq (box36653_5_gram112_run16_eq))

def box36653_5_gram112 : Tree 11 := .close 17 0xa051504154a0a150a14040a5a184a083405154808150a38550834083815253808250
private theorem box36653_5_gram112_checked : box36653_5_gram112.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram110_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram112_run (by decide +kernel)

def box36653_5_gram110 : Tree 11 := .split 8 0x5320a0524051548053a8a28540515480 0 8 (120189499548353) box36653_5_gram111 box36653_5_gram112
private theorem box36653_5_gram110_checked : box36653_5_gram110.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram104_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram110_run box36653_5_gram110_left_eq box36653_5_gram110_right_eq box36653_5_gram111_checked box36653_5_gram112_checked

def box36653_5_gram104 : Tree 11 := .split 0 0x0 5 8 (-43582074770383) box36653_5_gram105 box36653_5_gram110
private theorem box36653_5_gram104_checked : box36653_5_gram104.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram103_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram104_run box36653_5_gram104_left_eq box36653_5_gram104_right_eq box36653_5_gram105_checked box36653_5_gram110_checked

private def box36653_5_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram103_right.bind (run row36653Orientation.signs 1 0x4083))).map Grid.toRows)
private def box36653_5_gram113_run0 : Option (Grid 11) := box36653_5_gram113_run0Rows.map Grid.ofRows
private theorem box36653_5_gram113_run0_eq : (box36653_5_gram103_right.bind (run row36653Orientation.signs 1 0x4083)) = box36653_5_gram113_run0 := by decide +kernel

private theorem box36653_5_gram113_run : box36653_5_gram103_right.bind (run row36653Orientation.signs 1 0x4083) = box36653_5_gram113_run0 :=
  box36653_5_gram113_run0_eq

private def box36653_5_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram113_run0 0 0 5 8 (-43582074770383) false).map Grid.toRows)
private def box36653_5_gram113_left : Option (Grid 11) := box36653_5_gram113_leftRows.map Grid.ofRows
private theorem box36653_5_gram113_left_eq : splitChild? row36653Orientation.signs box36653_5_gram113_run0 0 0 5 8 (-43582074770383) false = box36653_5_gram113_left := by decide +kernel

private def box36653_5_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram113_run0 0 0 5 8 (-43582074770383) true).map Grid.toRows)
private def box36653_5_gram113_right : Option (Grid 11) := box36653_5_gram113_rightRows.map Grid.ofRows
private theorem box36653_5_gram113_right_eq : splitChild? row36653Orientation.signs box36653_5_gram113_run0 0 0 5 8 (-43582074770383) true = box36653_5_gram113_right := by decide +kernel

private def box36653_5_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram113_left.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_5_gram114_run0 : Option (Grid 11) := box36653_5_gram114_run0Rows.map Grid.ofRows
private theorem box36653_5_gram114_run0_eq : (box36653_5_gram113_left.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_5_gram114_run0 := by decide +kernel

private theorem box36653_5_gram114_run : box36653_5_gram113_left.bind (run row36653Orientation.signs 1 0x53a8) = box36653_5_gram114_run0 :=
  box36653_5_gram114_run0_eq

private def box36653_5_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram114_run0 0 0 0 5 (69117883029706) false).map Grid.toRows)
private def box36653_5_gram114_left : Option (Grid 11) := box36653_5_gram114_leftRows.map Grid.ofRows
private theorem box36653_5_gram114_left_eq : splitChild? row36653Orientation.signs box36653_5_gram114_run0 0 0 0 5 (69117883029706) false = box36653_5_gram114_left := by decide +kernel

private def box36653_5_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram114_run0 0 0 0 5 (69117883029706) true).map Grid.toRows)
private def box36653_5_gram114_right : Option (Grid 11) := box36653_5_gram114_rightRows.map Grid.ofRows
private theorem box36653_5_gram114_right_eq : splitChild? row36653Orientation.signs box36653_5_gram114_run0 0 0 0 5 (69117883029706) true = box36653_5_gram114_right := by decide +kernel

private def box36653_5_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram114_left.bind (run row36653Orientation.signs 8 0x53a8853053a8853053103180815282502150))).map Grid.toRows)
private def box36653_5_gram115_run0 : Option (Grid 11) := box36653_5_gram115_run0Rows.map Grid.ofRows
private theorem box36653_5_gram115_run0_eq : (box36653_5_gram114_left.bind (run row36653Orientation.signs 8 0x53a8853053a8853053103180815282502150)) = box36653_5_gram115_run0 := by decide +kernel

private def box36653_5_gram115_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram115_run0.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_5_gram115_run8 : Option (Grid 11) := box36653_5_gram115_run8Rows.map Grid.ofRows
private theorem box36653_5_gram115_run8_eq : (box36653_5_gram115_run0.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_5_gram115_run8 := by decide +kernel

private theorem box36653_5_gram115_run : box36653_5_gram114_left.bind (run row36653Orientation.signs 9 0x53a8853053a8853053103180815282502150) = box36653_5_gram115_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x53a8853053a8853053103180815282502150 box36653_5_gram115_run0_eq (box36653_5_gram115_run8_eq)

private def box36653_5_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram115_run8 0 0 0 8 (171261116067000) false).map Grid.toRows)
private def box36653_5_gram115_left : Option (Grid 11) := box36653_5_gram115_leftRows.map Grid.ofRows
private theorem box36653_5_gram115_left_eq : splitChild? row36653Orientation.signs box36653_5_gram115_run8 0 0 0 8 (171261116067000) false = box36653_5_gram115_left := by decide +kernel

private def box36653_5_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram115_run8 0 0 0 8 (171261116067000) true).map Grid.toRows)
private def box36653_5_gram115_right : Option (Grid 11) := box36653_5_gram115_rightRows.map Grid.ofRows
private theorem box36653_5_gram115_right_eq : splitChild? row36653Orientation.signs box36653_5_gram115_run8 0 0 0 8 (171261116067000) true = box36653_5_gram115_right := by decide +kernel

private def box36653_5_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram115_left.bind (run row36653Orientation.signs 2 0x80535380))).map Grid.toRows)
private def box36653_5_gram116_run0 : Option (Grid 11) := box36653_5_gram116_run0Rows.map Grid.ofRows
private theorem box36653_5_gram116_run0_eq : (box36653_5_gram115_left.bind (run row36653Orientation.signs 2 0x80535380)) = box36653_5_gram116_run0 := by decide +kernel

private theorem box36653_5_gram116_run : box36653_5_gram115_left.bind (run row36653Orientation.signs 2 0x80535380) = box36653_5_gram116_run0 :=
  box36653_5_gram116_run0_eq

def box36653_5_gram116 : Tree 11 := .close 2 0x80535380
private theorem box36653_5_gram116_checked : box36653_5_gram116.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram115_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram116_run (by decide +kernel)

private def box36653_5_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram115_right.bind (run row36653Orientation.signs 2 0x80535380))).map Grid.toRows)
private def box36653_5_gram117_run0 : Option (Grid 11) := box36653_5_gram117_run0Rows.map Grid.ofRows
private theorem box36653_5_gram117_run0_eq : (box36653_5_gram115_right.bind (run row36653Orientation.signs 2 0x80535380)) = box36653_5_gram117_run0 := by decide +kernel

private theorem box36653_5_gram117_run : box36653_5_gram115_right.bind (run row36653Orientation.signs 2 0x80535380) = box36653_5_gram117_run0 :=
  box36653_5_gram117_run0_eq

def box36653_5_gram117 : Tree 11 := .close 2 0x80535380
private theorem box36653_5_gram117_checked : box36653_5_gram117.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram115_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram117_run (by decide +kernel)

def box36653_5_gram115 : Tree 11 := .split 9 0x53a8853053a8853053103180815282502150 0 8 (171261116067000) box36653_5_gram116 box36653_5_gram117
private theorem box36653_5_gram115_checked : box36653_5_gram115.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram114_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram115_run box36653_5_gram115_left_eq box36653_5_gram115_right_eq box36653_5_gram116_checked box36653_5_gram117_checked

private def box36653_5_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram114_right.bind (run row36653Orientation.signs 5 0x53103180815282102150))).map Grid.toRows)
private def box36653_5_gram118_run0 : Option (Grid 11) := box36653_5_gram118_run0Rows.map Grid.ofRows
private theorem box36653_5_gram118_run0_eq : (box36653_5_gram114_right.bind (run row36653Orientation.signs 5 0x53103180815282102150)) = box36653_5_gram118_run0 := by decide +kernel

private theorem box36653_5_gram118_run : box36653_5_gram114_right.bind (run row36653Orientation.signs 5 0x53103180815282102150) = box36653_5_gram118_run0 :=
  box36653_5_gram118_run0_eq

private def box36653_5_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram118_run0 0 0 0 8 (171261116067000) false).map Grid.toRows)
private def box36653_5_gram118_left : Option (Grid 11) := box36653_5_gram118_leftRows.map Grid.ofRows
private theorem box36653_5_gram118_left_eq : splitChild? row36653Orientation.signs box36653_5_gram118_run0 0 0 0 8 (171261116067000) false = box36653_5_gram118_left := by decide +kernel

private def box36653_5_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram118_run0 0 0 0 8 (171261116067000) true).map Grid.toRows)
private def box36653_5_gram118_right : Option (Grid 11) := box36653_5_gram118_rightRows.map Grid.ofRows
private theorem box36653_5_gram118_right_eq : splitChild? row36653Orientation.signs box36653_5_gram118_run0 0 0 0 8 (171261116067000) true = box36653_5_gram118_right := by decide +kernel

private def box36653_5_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram118_left.bind (run row36653Orientation.signs 4 0x8350853050835380))).map Grid.toRows)
private def box36653_5_gram119_run0 : Option (Grid 11) := box36653_5_gram119_run0Rows.map Grid.ofRows
private theorem box36653_5_gram119_run0_eq : (box36653_5_gram118_left.bind (run row36653Orientation.signs 4 0x8350853050835380)) = box36653_5_gram119_run0 := by decide +kernel

private theorem box36653_5_gram119_run : box36653_5_gram118_left.bind (run row36653Orientation.signs 4 0x8350853050835380) = box36653_5_gram119_run0 :=
  box36653_5_gram119_run0_eq

def box36653_5_gram119 : Tree 11 := .close 4 0x8350853050835380
private theorem box36653_5_gram119_checked : box36653_5_gram119.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram118_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram119_run (by decide +kernel)

private def box36653_5_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram118_right.bind (run row36653Orientation.signs 8 0x8350853053a8a34253804380531042104286a2854083438031808210))).map Grid.toRows)
private def box36653_5_gram120_run0 : Option (Grid 11) := box36653_5_gram120_run0Rows.map Grid.ofRows
private theorem box36653_5_gram120_run0_eq : (box36653_5_gram118_right.bind (run row36653Orientation.signs 8 0x8350853053a8a34253804380531042104286a2854083438031808210)) = box36653_5_gram120_run0 := by decide +kernel

private def box36653_5_gram120_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram120_run0.bind (run row36653Orientation.signs 6 0x8350853053a8a34253804380))).map Grid.toRows)
private def box36653_5_gram120_run8 : Option (Grid 11) := box36653_5_gram120_run8Rows.map Grid.ofRows
private theorem box36653_5_gram120_run8_eq : (box36653_5_gram120_run0.bind (run row36653Orientation.signs 6 0x8350853053a8a34253804380)) = box36653_5_gram120_run8 := by decide +kernel

private theorem box36653_5_gram120_run : box36653_5_gram118_right.bind (run row36653Orientation.signs 14 0x8350853053a8a34253804380531042104286a2854083438031808210) = box36653_5_gram120_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x8350853053a8a34253804380531042104286a2854083438031808210 box36653_5_gram120_run0_eq (box36653_5_gram120_run8_eq)

def box36653_5_gram120 : Tree 11 := .close 14 0x8350853053a8a34253804380531042104286a2854083438031808210
private theorem box36653_5_gram120_checked : box36653_5_gram120.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram118_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram120_run (by decide +kernel)

def box36653_5_gram118 : Tree 11 := .split 5 0x53103180815282102150 0 8 (171261116067000) box36653_5_gram119 box36653_5_gram120
private theorem box36653_5_gram118_checked : box36653_5_gram118.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram114_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram118_run box36653_5_gram118_left_eq box36653_5_gram118_right_eq box36653_5_gram119_checked box36653_5_gram120_checked

def box36653_5_gram114 : Tree 11 := .split 1 0x53a8 0 5 (69117883029706) box36653_5_gram115 box36653_5_gram118
private theorem box36653_5_gram114_checked : box36653_5_gram114.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram113_left = true :=
  Tree.checkToFrom_split_eq box36653_5_gram114_run box36653_5_gram114_left_eq box36653_5_gram114_right_eq box36653_5_gram115_checked box36653_5_gram118_checked

private def box36653_5_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram113_right.bind (run row36653Orientation.signs 6 0x5310318053a8a28581528250))).map Grid.toRows)
private def box36653_5_gram121_run0 : Option (Grid 11) := box36653_5_gram121_run0Rows.map Grid.ofRows
private theorem box36653_5_gram121_run0_eq : (box36653_5_gram113_right.bind (run row36653Orientation.signs 6 0x5310318053a8a28581528250)) = box36653_5_gram121_run0 := by decide +kernel

private theorem box36653_5_gram121_run : box36653_5_gram113_right.bind (run row36653Orientation.signs 6 0x5310318053a8a28581528250) = box36653_5_gram121_run0 :=
  box36653_5_gram121_run0_eq

private def box36653_5_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram121_run0 0 0 0 5 (69117883029706) false).map Grid.toRows)
private def box36653_5_gram121_left : Option (Grid 11) := box36653_5_gram121_leftRows.map Grid.ofRows
private theorem box36653_5_gram121_left_eq : splitChild? row36653Orientation.signs box36653_5_gram121_run0 0 0 0 5 (69117883029706) false = box36653_5_gram121_left := by decide +kernel

private def box36653_5_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram121_run0 0 0 0 5 (69117883029706) true).map Grid.toRows)
private def box36653_5_gram121_right : Option (Grid 11) := box36653_5_gram121_rightRows.map Grid.ofRows
private theorem box36653_5_gram121_right_eq : splitChild? row36653Orientation.signs box36653_5_gram121_run0 0 0 0 5 (69117883029706) true = box36653_5_gram121_right := by decide +kernel

private def box36653_5_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram121_left.bind (run row36653Orientation.signs 3 0x805353808530))).map Grid.toRows)
private def box36653_5_gram122_run0 : Option (Grid 11) := box36653_5_gram122_run0Rows.map Grid.ofRows
private theorem box36653_5_gram122_run0_eq : (box36653_5_gram121_left.bind (run row36653Orientation.signs 3 0x805353808530)) = box36653_5_gram122_run0 := by decide +kernel

private theorem box36653_5_gram122_run : box36653_5_gram121_left.bind (run row36653Orientation.signs 3 0x805353808530) = box36653_5_gram122_run0 :=
  box36653_5_gram122_run0_eq

def box36653_5_gram122 : Tree 11 := .close 3 0x805353808530
private theorem box36653_5_gram122_checked : box36653_5_gram122.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram121_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram122_run (by decide +kernel)

private def box36653_5_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram121_right.bind (run row36653Orientation.signs 7 0xa3858152a0525380825021505410))).map Grid.toRows)
private def box36653_5_gram123_run0 : Option (Grid 11) := box36653_5_gram123_run0Rows.map Grid.ofRows
private theorem box36653_5_gram123_run0_eq : (box36653_5_gram121_right.bind (run row36653Orientation.signs 7 0xa3858152a0525380825021505410)) = box36653_5_gram123_run0 := by decide +kernel

private theorem box36653_5_gram123_run : box36653_5_gram121_right.bind (run row36653Orientation.signs 7 0xa3858152a0525380825021505410) = box36653_5_gram123_run0 :=
  box36653_5_gram123_run0_eq

private def box36653_5_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram123_run0 0 0 0 8 (171261116067000) false).map Grid.toRows)
private def box36653_5_gram123_left : Option (Grid 11) := box36653_5_gram123_leftRows.map Grid.ofRows
private theorem box36653_5_gram123_left_eq : splitChild? row36653Orientation.signs box36653_5_gram123_run0 0 0 0 8 (171261116067000) false = box36653_5_gram123_left := by decide +kernel

private def box36653_5_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_5_gram123_run0 0 0 0 8 (171261116067000) true).map Grid.toRows)
private def box36653_5_gram123_right : Option (Grid 11) := box36653_5_gram123_rightRows.map Grid.ofRows
private theorem box36653_5_gram123_right_eq : splitChild? row36653Orientation.signs box36653_5_gram123_run0 0 0 0 8 (171261116067000) true = box36653_5_gram123_right := by decide +kernel

private def box36653_5_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram123_left.bind (run row36653Orientation.signs 8 0x504154a0a054a083508340834051548053804380))).map Grid.toRows)
private def box36653_5_gram124_run0 : Option (Grid 11) := box36653_5_gram124_run0Rows.map Grid.ofRows
private theorem box36653_5_gram124_run0_eq : (box36653_5_gram123_left.bind (run row36653Orientation.signs 8 0x504154a0a054a083508340834051548053804380)) = box36653_5_gram124_run0 := by decide +kernel

private def box36653_5_gram124_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram124_run0.bind (run row36653Orientation.signs 2 0x504154a0))).map Grid.toRows)
private def box36653_5_gram124_run8 : Option (Grid 11) := box36653_5_gram124_run8Rows.map Grid.ofRows
private theorem box36653_5_gram124_run8_eq : (box36653_5_gram124_run0.bind (run row36653Orientation.signs 2 0x504154a0)) = box36653_5_gram124_run8 := by decide +kernel

private theorem box36653_5_gram124_run : box36653_5_gram123_left.bind (run row36653Orientation.signs 10 0x504154a0a054a083508340834051548053804380) = box36653_5_gram124_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x504154a0a054a083508340834051548053804380 box36653_5_gram124_run0_eq (box36653_5_gram124_run8_eq)

def box36653_5_gram124 : Tree 11 := .close 10 0x504154a0a054a083508340834051548053804380
private theorem box36653_5_gram124_checked : box36653_5_gram124.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram123_left = true :=
  Tree.checkToFrom_close_eq box36653_5_gram124_run (by decide +kernel)

private def box36653_5_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram123_right.bind (run row36653Orientation.signs 8 0x32a4a2544263438264305410421032104286a2853184608340834081438081508210))).map Grid.toRows)
private def box36653_5_gram125_run0 : Option (Grid 11) := box36653_5_gram125_run0Rows.map Grid.ofRows
private theorem box36653_5_gram125_run0_eq : (box36653_5_gram123_right.bind (run row36653Orientation.signs 8 0x32a4a2544263438264305410421032104286a2853184608340834081438081508210)) = box36653_5_gram125_run0 := by decide +kernel

private def box36653_5_gram125_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram125_run0.bind (run row36653Orientation.signs 8 0x32a4a2544263438264305410421032104286))).map Grid.toRows)
private def box36653_5_gram125_run8 : Option (Grid 11) := box36653_5_gram125_run8Rows.map Grid.ofRows
private theorem box36653_5_gram125_run8_eq : (box36653_5_gram125_run0.bind (run row36653Orientation.signs 8 0x32a4a2544263438264305410421032104286)) = box36653_5_gram125_run8 := by decide +kernel

private def box36653_5_gram125_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_5_gram125_run8.bind (run row36653Orientation.signs 1 0x32a4))).map Grid.toRows)
private def box36653_5_gram125_run16 : Option (Grid 11) := box36653_5_gram125_run16Rows.map Grid.ofRows
private theorem box36653_5_gram125_run16_eq : (box36653_5_gram125_run8.bind (run row36653Orientation.signs 1 0x32a4)) = box36653_5_gram125_run16 := by decide +kernel

private theorem box36653_5_gram125_run : box36653_5_gram123_right.bind (run row36653Orientation.signs 17 0x32a4a2544263438264305410421032104286a2853184608340834081438081508210) = box36653_5_gram125_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x32a4a2544263438264305410421032104286a2853184608340834081438081508210 box36653_5_gram125_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x32a4a2544263438264305410421032104286 box36653_5_gram125_run8_eq (box36653_5_gram125_run16_eq))

def box36653_5_gram125 : Tree 11 := .close 17 0x32a4a2544263438264305410421032104286a2853184608340834081438081508210
private theorem box36653_5_gram125_checked : box36653_5_gram125.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram123_right = true :=
  Tree.checkToFrom_close_eq box36653_5_gram125_run (by decide +kernel)

def box36653_5_gram123 : Tree 11 := .split 7 0xa3858152a0525380825021505410 0 8 (171261116067000) box36653_5_gram124 box36653_5_gram125
private theorem box36653_5_gram123_checked : box36653_5_gram123.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram121_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram123_run box36653_5_gram123_left_eq box36653_5_gram123_right_eq box36653_5_gram124_checked box36653_5_gram125_checked

def box36653_5_gram121 : Tree 11 := .split 6 0x5310318053a8a28581528250 0 5 (69117883029706) box36653_5_gram122 box36653_5_gram123
private theorem box36653_5_gram121_checked : box36653_5_gram121.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram113_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram121_run box36653_5_gram121_left_eq box36653_5_gram121_right_eq box36653_5_gram122_checked box36653_5_gram123_checked

def box36653_5_gram113 : Tree 11 := .split 1 0x4083 5 8 (-43582074770383) box36653_5_gram114 box36653_5_gram121
private theorem box36653_5_gram113_checked : box36653_5_gram113.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram103_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram113_run box36653_5_gram113_left_eq box36653_5_gram113_right_eq box36653_5_gram114_checked box36653_5_gram121_checked

def box36653_5_gram103 : Tree 11 := .split 1 0x2150 0 8 (145725307807677) box36653_5_gram104 box36653_5_gram113
private theorem box36653_5_gram103_checked : box36653_5_gram103.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram97_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram103_run box36653_5_gram103_left_eq box36653_5_gram103_right_eq box36653_5_gram104_checked box36653_5_gram113_checked

def box36653_5_gram97 : Tree 11 := .split 1 0x53a8 0 5 (43582074770383) box36653_5_gram98 box36653_5_gram103
private theorem box36653_5_gram97_checked : box36653_5_gram97.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram43_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram97_run box36653_5_gram97_left_eq box36653_5_gram97_right_eq box36653_5_gram98_checked box36653_5_gram103_checked

def box36653_5_gram43 : Tree 11 := .split 0 0x0 5 8 (-94653691289030) box36653_5_gram44 box36653_5_gram97
theorem box36653_5_gram43_checked : box36653_5_gram43.checkToFrom row36653Orientation.signs (fun _ => false) box36653_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box36653_5_gram43_run box36653_5_gram43_left_eq box36653_5_gram43_right_eq box36653_5_gram44_checked box36653_5_gram97_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
