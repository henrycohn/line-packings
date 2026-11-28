module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box04.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box04.Bounds

/-! # Gram checks for row 36653 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36653_4_gram41_run : box36653_4_gram1_right.bind (run row36653Orientation.signs 0 0x0) = box36653_4_gram1_right :=
  run_from_zero row36653Orientation.signs 0 box36653_4_gram1_right

private def box36653_4_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram1_right 0 0 5 8 (-93839636603959) false).map Grid.toRows)
private def box36653_4_gram41_left : Option (Grid 11) := box36653_4_gram41_leftRows.map Grid.ofRows
private theorem box36653_4_gram41_left_eq : splitChild? row36653Orientation.signs box36653_4_gram1_right 0 0 5 8 (-93839636603959) false = box36653_4_gram41_left := by decide +kernel

private def box36653_4_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram1_right 0 0 5 8 (-93839636603959) true).map Grid.toRows)
private def box36653_4_gram41_right : Option (Grid 11) := box36653_4_gram41_rightRows.map Grid.ofRows
private theorem box36653_4_gram41_right_eq : splitChild? row36653Orientation.signs box36653_4_gram1_right 0 0 5 8 (-93839636603959) true = box36653_4_gram41_right := by decide +kernel

private theorem box36653_4_gram42_run : box36653_4_gram41_left.bind (run row36653Orientation.signs 0 0x0) = box36653_4_gram41_left :=
  run_from_zero row36653Orientation.signs 0 box36653_4_gram41_left

private def box36653_4_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram41_left 0 0 0 5 (42575925275774) false).map Grid.toRows)
private def box36653_4_gram42_left : Option (Grid 11) := box36653_4_gram42_leftRows.map Grid.ofRows
private theorem box36653_4_gram42_left_eq : splitChild? row36653Orientation.signs box36653_4_gram41_left 0 0 0 5 (42575925275774) false = box36653_4_gram42_left := by decide +kernel

private def box36653_4_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram41_left 0 0 0 5 (42575925275774) true).map Grid.toRows)
private def box36653_4_gram42_right : Option (Grid 11) := box36653_4_gram42_rightRows.map Grid.ofRows
private theorem box36653_4_gram42_right_eq : splitChild? row36653Orientation.signs box36653_4_gram41_left 0 0 0 5 (42575925275774) true = box36653_4_gram42_right := by decide +kernel

private def box36653_4_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram42_left.bind (run row36653Orientation.signs 4 0x2150425150212150))).map Grid.toRows)
private def box36653_4_gram43_run0 : Option (Grid 11) := box36653_4_gram43_run0Rows.map Grid.ofRows
private theorem box36653_4_gram43_run0_eq : (box36653_4_gram42_left.bind (run row36653Orientation.signs 4 0x2150425150212150)) = box36653_4_gram43_run0 := by decide +kernel

private theorem box36653_4_gram43_run : box36653_4_gram42_left.bind (run row36653Orientation.signs 4 0x2150425150212150) = box36653_4_gram43_run0 :=
  box36653_4_gram43_run0_eq

private def box36653_4_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram43_run0 0 0 0 8 (145103347932143) false).map Grid.toRows)
private def box36653_4_gram43_left : Option (Grid 11) := box36653_4_gram43_leftRows.map Grid.ofRows
private theorem box36653_4_gram43_left_eq : splitChild? row36653Orientation.signs box36653_4_gram43_run0 0 0 0 8 (145103347932143) false = box36653_4_gram43_left := by decide +kernel

private def box36653_4_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram43_run0 0 0 0 8 (145103347932143) true).map Grid.toRows)
private def box36653_4_gram43_right : Option (Grid 11) := box36653_4_gram43_rightRows.map Grid.ofRows
private theorem box36653_4_gram43_right_eq : splitChild? row36653Orientation.signs box36653_4_gram43_run0 0 0 0 8 (145103347932143) true = box36653_4_gram43_right := by decide +kernel

private def box36653_4_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram43_left.bind (run row36653Orientation.signs 5 0x5310a083318081508210))).map Grid.toRows)
private def box36653_4_gram44_run0 : Option (Grid 11) := box36653_4_gram44_run0Rows.map Grid.ofRows
private theorem box36653_4_gram44_run0_eq : (box36653_4_gram43_left.bind (run row36653Orientation.signs 5 0x5310a083318081508210)) = box36653_4_gram44_run0 := by decide +kernel

private theorem box36653_4_gram44_run : box36653_4_gram43_left.bind (run row36653Orientation.signs 5 0x5310a083318081508210) = box36653_4_gram44_run0 :=
  box36653_4_gram44_run0_eq

private def box36653_4_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram44_run0 0 0 5 8 (-145103347932144) false).map Grid.toRows)
private def box36653_4_gram44_left : Option (Grid 11) := box36653_4_gram44_leftRows.map Grid.ofRows
private theorem box36653_4_gram44_left_eq : splitChild? row36653Orientation.signs box36653_4_gram44_run0 0 0 5 8 (-145103347932144) false = box36653_4_gram44_left := by decide +kernel

private def box36653_4_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram44_run0 0 0 5 8 (-145103347932144) true).map Grid.toRows)
private def box36653_4_gram44_right : Option (Grid 11) := box36653_4_gram44_rightRows.map Grid.ofRows
private theorem box36653_4_gram44_right_eq : splitChild? row36653Orientation.signs box36653_4_gram44_run0 0 0 5 8 (-145103347932144) true = box36653_4_gram44_right := by decide +kernel

private def box36653_4_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram44_left.bind (run row36653Orientation.signs 8 0xa054a083a052a34243805410421040a5a285a0528210321054a8a2858150))).map Grid.toRows)
private def box36653_4_gram45_run0 : Option (Grid 11) := box36653_4_gram45_run0Rows.map Grid.ofRows
private theorem box36653_4_gram45_run0_eq : (box36653_4_gram44_left.bind (run row36653Orientation.signs 8 0xa054a083a052a34243805410421040a5a285a0528210321054a8a2858150)) = box36653_4_gram45_run0 := by decide +kernel

private def box36653_4_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram45_run0.bind (run row36653Orientation.signs 7 0xa054a083a052a342438054104210))).map Grid.toRows)
private def box36653_4_gram45_run8 : Option (Grid 11) := box36653_4_gram45_run8Rows.map Grid.ofRows
private theorem box36653_4_gram45_run8_eq : (box36653_4_gram45_run0.bind (run row36653Orientation.signs 7 0xa054a083a052a342438054104210)) = box36653_4_gram45_run8 := by decide +kernel

private theorem box36653_4_gram45_run : box36653_4_gram44_left.bind (run row36653Orientation.signs 15 0xa054a083a052a34243805410421040a5a285a0528210321054a8a2858150) = box36653_4_gram45_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0xa054a083a052a34243805410421040a5a285a0528210321054a8a2858150 box36653_4_gram45_run0_eq (box36653_4_gram45_run8_eq)

def box36653_4_gram45 : Tree 11 := .close 15 0xa054a083a052a34243805410421040a5a285a0528210321054a8a2858150
private theorem box36653_4_gram45_checked : box36653_4_gram45.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram44_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram45_run (by decide +kernel)

private def box36653_4_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram44_right.bind (run row36653Orientation.signs 3 0x853053a85380))).map Grid.toRows)
private def box36653_4_gram46_run0 : Option (Grid 11) := box36653_4_gram46_run0Rows.map Grid.ofRows
private theorem box36653_4_gram46_run0_eq : (box36653_4_gram44_right.bind (run row36653Orientation.signs 3 0x853053a85380)) = box36653_4_gram46_run0 := by decide +kernel

private theorem box36653_4_gram46_run : box36653_4_gram44_right.bind (run row36653Orientation.signs 3 0x853053a85380) = box36653_4_gram46_run0 :=
  box36653_4_gram46_run0_eq

def box36653_4_gram46 : Tree 11 := .close 3 0x853053a85380
private theorem box36653_4_gram46_checked : box36653_4_gram46.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram44_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram46_run (by decide +kernel)

def box36653_4_gram44 : Tree 11 := .split 5 0x5310a083318081508210 5 8 (-145103347932144) box36653_4_gram45 box36653_4_gram46
private theorem box36653_4_gram44_checked : box36653_4_gram44.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram43_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram44_run box36653_4_gram44_left_eq box36653_4_gram44_right_eq box36653_4_gram45_checked box36653_4_gram46_checked

private def box36653_4_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram43_right.bind (run row36653Orientation.signs 8 0x43804210408343805360652053108210321060834083318081508130))).map Grid.toRows)
private def box36653_4_gram47_run0 : Option (Grid 11) := box36653_4_gram47_run0Rows.map Grid.ofRows
private theorem box36653_4_gram47_run0_eq : (box36653_4_gram43_right.bind (run row36653Orientation.signs 8 0x43804210408343805360652053108210321060834083318081508130)) = box36653_4_gram47_run0 := by decide +kernel

private def box36653_4_gram47_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram47_run0.bind (run row36653Orientation.signs 6 0x438042104083438053606520))).map Grid.toRows)
private def box36653_4_gram47_run8 : Option (Grid 11) := box36653_4_gram47_run8Rows.map Grid.ofRows
private theorem box36653_4_gram47_run8_eq : (box36653_4_gram47_run0.bind (run row36653Orientation.signs 6 0x438042104083438053606520)) = box36653_4_gram47_run8 := by decide +kernel

private theorem box36653_4_gram47_run : box36653_4_gram43_right.bind (run row36653Orientation.signs 14 0x43804210408343805360652053108210321060834083318081508130) = box36653_4_gram47_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x43804210408343805360652053108210321060834083318081508130 box36653_4_gram47_run0_eq (box36653_4_gram47_run8_eq)

private def box36653_4_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram47_run8 0 0 5 8 (-145103347932144) false).map Grid.toRows)
private def box36653_4_gram47_left : Option (Grid 11) := box36653_4_gram47_leftRows.map Grid.ofRows
private theorem box36653_4_gram47_left_eq : splitChild? row36653Orientation.signs box36653_4_gram47_run8 0 0 5 8 (-145103347932144) false = box36653_4_gram47_left := by decide +kernel

private def box36653_4_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram47_run8 0 0 5 8 (-145103347932144) true).map Grid.toRows)
private def box36653_4_gram47_right : Option (Grid 11) := box36653_4_gram47_rightRows.map Grid.ofRows
private theorem box36653_4_gram47_right_eq : splitChild? row36653Orientation.signs box36653_4_gram47_run8 0 0 5 8 (-145103347932144) true = box36653_4_gram47_right := by decide +kernel

private def box36653_4_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram47_left.bind (run row36653Orientation.signs 8 0x6350653053a860a8a054a083a052a34243804210a685a28542514051321065a854a882a531808150))).map Grid.toRows)
private def box36653_4_gram48_run0 : Option (Grid 11) := box36653_4_gram48_run0Rows.map Grid.ofRows
private theorem box36653_4_gram48_run0_eq : (box36653_4_gram47_left.bind (run row36653Orientation.signs 8 0x6350653053a860a8a054a083a052a34243804210a685a28542514051321065a854a882a531808150)) = box36653_4_gram48_run0 := by decide +kernel

private def box36653_4_gram48_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram48_run0.bind (run row36653Orientation.signs 8 0x6350653053a860a8a054a083a052a34243804210a685a285))).map Grid.toRows)
private def box36653_4_gram48_run8 : Option (Grid 11) := box36653_4_gram48_run8Rows.map Grid.ofRows
private theorem box36653_4_gram48_run8_eq : (box36653_4_gram48_run0.bind (run row36653Orientation.signs 8 0x6350653053a860a8a054a083a052a34243804210a685a285)) = box36653_4_gram48_run8 := by decide +kernel

private def box36653_4_gram48_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram48_run8.bind (run row36653Orientation.signs 4 0x6350653053a860a8))).map Grid.toRows)
private def box36653_4_gram48_run16 : Option (Grid 11) := box36653_4_gram48_run16Rows.map Grid.ofRows
private theorem box36653_4_gram48_run16_eq : (box36653_4_gram48_run8.bind (run row36653Orientation.signs 4 0x6350653053a860a8)) = box36653_4_gram48_run16 := by decide +kernel

private theorem box36653_4_gram48_run : box36653_4_gram47_left.bind (run row36653Orientation.signs 20 0x6350653053a860a8a054a083a052a34243804210a685a28542514051321065a854a882a531808150) = box36653_4_gram48_run16 :=
  run_from_eq row36653Orientation.signs 8 12 0x6350653053a860a8a054a083a052a34243804210a685a28542514051321065a854a882a531808150 box36653_4_gram48_run0_eq (run_from_eq row36653Orientation.signs 8 4 0x6350653053a860a8a054a083a052a34243804210a685a285 box36653_4_gram48_run8_eq (box36653_4_gram48_run16_eq))

def box36653_4_gram48 : Tree 11 := .close 20 0x6350653053a860a8a054a083a052a34243804210a685a28542514051321065a854a882a531808150
private theorem box36653_4_gram48_checked : box36653_4_gram48.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram47_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram48_run (by decide +kernel)

private def box36653_4_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram47_right.bind (run row36653Orientation.signs 8 0x653053a860536052a3428530653053a8a2858250))).map Grid.toRows)
private def box36653_4_gram49_run0 : Option (Grid 11) := box36653_4_gram49_run0Rows.map Grid.ofRows
private theorem box36653_4_gram49_run0_eq : (box36653_4_gram47_right.bind (run row36653Orientation.signs 8 0x653053a860536052a3428530653053a8a2858250)) = box36653_4_gram49_run0 := by decide +kernel

private def box36653_4_gram49_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram49_run0.bind (run row36653Orientation.signs 2 0x653053a8))).map Grid.toRows)
private def box36653_4_gram49_run8 : Option (Grid 11) := box36653_4_gram49_run8Rows.map Grid.ofRows
private theorem box36653_4_gram49_run8_eq : (box36653_4_gram49_run0.bind (run row36653Orientation.signs 2 0x653053a8)) = box36653_4_gram49_run8 := by decide +kernel

private theorem box36653_4_gram49_run : box36653_4_gram47_right.bind (run row36653Orientation.signs 10 0x653053a860536052a3428530653053a8a2858250) = box36653_4_gram49_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x653053a860536052a3428530653053a8a2858250 box36653_4_gram49_run0_eq (box36653_4_gram49_run8_eq)

def box36653_4_gram49 : Tree 11 := .close 10 0x653053a860536052a3428530653053a8a2858250
private theorem box36653_4_gram49_checked : box36653_4_gram49.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram47_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram49_run (by decide +kernel)

def box36653_4_gram47 : Tree 11 := .split 14 0x43804210408343805360652053108210321060834083318081508130 5 8 (-145103347932144) box36653_4_gram48 box36653_4_gram49
private theorem box36653_4_gram47_checked : box36653_4_gram47.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram43_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram47_run box36653_4_gram47_left_eq box36653_4_gram47_right_eq box36653_4_gram48_checked box36653_4_gram49_checked

def box36653_4_gram43 : Tree 11 := .split 4 0x2150425150212150 0 8 (145103347932143) box36653_4_gram44 box36653_4_gram47
private theorem box36653_4_gram43_checked : box36653_4_gram43.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram42_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram43_run box36653_4_gram43_left_eq box36653_4_gram43_right_eq box36653_4_gram44_checked box36653_4_gram47_checked

private def box36653_4_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram42_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_4_gram50_run0 : Option (Grid 11) := box36653_4_gram50_run0Rows.map Grid.ofRows
private theorem box36653_4_gram50_run0_eq : (box36653_4_gram42_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_4_gram50_run0 := by decide +kernel

private theorem box36653_4_gram50_run : box36653_4_gram42_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_4_gram50_run0 :=
  box36653_4_gram50_run0_eq

private def box36653_4_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram50_run0 0 0 0 8 (145103347932143) false).map Grid.toRows)
private def box36653_4_gram50_left : Option (Grid 11) := box36653_4_gram50_leftRows.map Grid.ofRows
private theorem box36653_4_gram50_left_eq : splitChild? row36653Orientation.signs box36653_4_gram50_run0 0 0 0 8 (145103347932143) false = box36653_4_gram50_left := by decide +kernel

private def box36653_4_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram50_run0 0 0 0 8 (145103347932143) true).map Grid.toRows)
private def box36653_4_gram50_right : Option (Grid 11) := box36653_4_gram50_rightRows.map Grid.ofRows
private theorem box36653_4_gram50_right_eq : splitChild? row36653Orientation.signs box36653_4_gram50_run0 0 0 0 8 (145103347932143) true = box36653_4_gram50_right := by decide +kernel

private def box36653_4_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram50_left.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_4_gram51_run0 : Option (Grid 11) := box36653_4_gram51_run0Rows.map Grid.ofRows
private theorem box36653_4_gram51_run0_eq : (box36653_4_gram50_left.bind (run row36653Orientation.signs 1 0xa083)) = box36653_4_gram51_run0 := by decide +kernel

private theorem box36653_4_gram51_run : box36653_4_gram50_left.bind (run row36653Orientation.signs 1 0xa083) = box36653_4_gram51_run0 :=
  box36653_4_gram51_run0_eq

private def box36653_4_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram51_run0 0 0 5 8 (-145103347932144) false).map Grid.toRows)
private def box36653_4_gram51_left : Option (Grid 11) := box36653_4_gram51_leftRows.map Grid.ofRows
private theorem box36653_4_gram51_left_eq : splitChild? row36653Orientation.signs box36653_4_gram51_run0 0 0 5 8 (-145103347932144) false = box36653_4_gram51_left := by decide +kernel

private def box36653_4_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram51_run0 0 0 5 8 (-145103347932144) true).map Grid.toRows)
private def box36653_4_gram51_right : Option (Grid 11) := box36653_4_gram51_rightRows.map Grid.ofRows
private theorem box36653_4_gram51_right_eq : splitChild? row36653Orientation.signs box36653_4_gram51_run0 0 0 5 8 (-145103347932144) true = box36653_4_gram51_right := by decide +kernel

private def box36653_4_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram51_left.bind (run row36653Orientation.signs 6 0xa1546052318065a854a881a5))).map Grid.toRows)
private def box36653_4_gram52_run0 : Option (Grid 11) := box36653_4_gram52_run0Rows.map Grid.ofRows
private theorem box36653_4_gram52_run0_eq : (box36653_4_gram51_left.bind (run row36653Orientation.signs 6 0xa1546052318065a854a881a5)) = box36653_4_gram52_run0 := by decide +kernel

private theorem box36653_4_gram52_run : box36653_4_gram51_left.bind (run row36653Orientation.signs 6 0xa1546052318065a854a881a5) = box36653_4_gram52_run0 :=
  box36653_4_gram52_run0_eq

private def box36653_4_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram52_run0 0 0 0 5 (68207780939866) false).map Grid.toRows)
private def box36653_4_gram52_left : Option (Grid 11) := box36653_4_gram52_leftRows.map Grid.ofRows
private theorem box36653_4_gram52_left_eq : splitChild? row36653Orientation.signs box36653_4_gram52_run0 0 0 0 5 (68207780939866) false = box36653_4_gram52_left := by decide +kernel

private def box36653_4_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram52_run0 0 0 0 5 (68207780939866) true).map Grid.toRows)
private def box36653_4_gram52_right : Option (Grid 11) := box36653_4_gram52_rightRows.map Grid.ofRows
private theorem box36653_4_gram52_right_eq : splitChild? row36653Orientation.signs box36653_4_gram52_run0 0 0 0 5 (68207780939866) true = box36653_4_gram52_right := by decide +kernel

private def box36653_4_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram52_left.bind (run row36653Orientation.signs 8 0xa052a285821040515360815021505310))).map Grid.toRows)
private def box36653_4_gram53_run0 : Option (Grid 11) := box36653_4_gram53_run0Rows.map Grid.ofRows
private theorem box36653_4_gram53_run0_eq : (box36653_4_gram52_left.bind (run row36653Orientation.signs 8 0xa052a285821040515360815021505310)) = box36653_4_gram53_run0 := by decide +kernel

private theorem box36653_4_gram53_run : box36653_4_gram52_left.bind (run row36653Orientation.signs 8 0xa052a285821040515360815021505310) = box36653_4_gram53_run0 :=
  box36653_4_gram53_run0_eq

private def box36653_4_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram53_run0 0 0 0 8 (119471492268051) false).map Grid.toRows)
private def box36653_4_gram53_left : Option (Grid 11) := box36653_4_gram53_leftRows.map Grid.ofRows
private theorem box36653_4_gram53_left_eq : splitChild? row36653Orientation.signs box36653_4_gram53_run0 0 0 0 8 (119471492268051) false = box36653_4_gram53_left := by decide +kernel

private def box36653_4_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram53_run0 0 0 0 8 (119471492268051) true).map Grid.toRows)
private def box36653_4_gram53_right : Option (Grid 11) := box36653_4_gram53_rightRows.map Grid.ofRows
private theorem box36653_4_gram53_right_eq : splitChild? row36653Orientation.signs box36653_4_gram53_run0 0 0 0 8 (119471492268051) true = box36653_4_gram53_right := by decide +kernel

private def box36653_4_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram53_left.bind (run row36653Orientation.signs 8 0xa054a083a052a34243804210321040a5a285a0838210))).map Grid.toRows)
private def box36653_4_gram54_run0 : Option (Grid 11) := box36653_4_gram54_run0Rows.map Grid.ofRows
private theorem box36653_4_gram54_run0_eq : (box36653_4_gram53_left.bind (run row36653Orientation.signs 8 0xa054a083a052a34243804210321040a5a285a0838210)) = box36653_4_gram54_run0 := by decide +kernel

private def box36653_4_gram54_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram54_run0.bind (run row36653Orientation.signs 3 0xa054a083a052))).map Grid.toRows)
private def box36653_4_gram54_run8 : Option (Grid 11) := box36653_4_gram54_run8Rows.map Grid.ofRows
private theorem box36653_4_gram54_run8_eq : (box36653_4_gram54_run0.bind (run row36653Orientation.signs 3 0xa054a083a052)) = box36653_4_gram54_run8 := by decide +kernel

private theorem box36653_4_gram54_run : box36653_4_gram53_left.bind (run row36653Orientation.signs 11 0xa054a083a052a34243804210321040a5a285a0838210) = box36653_4_gram54_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0xa054a083a052a34243804210321040a5a285a0838210 box36653_4_gram54_run0_eq (box36653_4_gram54_run8_eq)

def box36653_4_gram54 : Tree 11 := .close 11 0xa054a083a052a34243804210321040a5a285a0838210
private theorem box36653_4_gram54_checked : box36653_4_gram54.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram53_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram54_run (by decide +kernel)

private def box36653_4_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram53_right.bind (run row36653Orientation.signs 4 0xa054a052a2858210))).map Grid.toRows)
private def box36653_4_gram55_run0 : Option (Grid 11) := box36653_4_gram55_run0Rows.map Grid.ofRows
private theorem box36653_4_gram55_run0_eq : (box36653_4_gram53_right.bind (run row36653Orientation.signs 4 0xa054a052a2858210)) = box36653_4_gram55_run0 := by decide +kernel

private theorem box36653_4_gram55_run : box36653_4_gram53_right.bind (run row36653Orientation.signs 4 0xa054a052a2858210) = box36653_4_gram55_run0 :=
  box36653_4_gram55_run0_eq

private def box36653_4_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram55_run0 0 0 5 8 (-170735203596236) false).map Grid.toRows)
private def box36653_4_gram55_left : Option (Grid 11) := box36653_4_gram55_leftRows.map Grid.ofRows
private theorem box36653_4_gram55_left_eq : splitChild? row36653Orientation.signs box36653_4_gram55_run0 0 0 5 8 (-170735203596236) false = box36653_4_gram55_left := by decide +kernel

private def box36653_4_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram55_run0 0 0 5 8 (-170735203596236) true).map Grid.toRows)
private def box36653_4_gram55_right : Option (Grid 11) := box36653_4_gram55_rightRows.map Grid.ofRows
private theorem box36653_4_gram55_right_eq : splitChild? row36653Orientation.signs box36653_4_gram55_run0 0 0 5 8 (-170735203596236) true = box36653_4_gram55_right := by decide +kernel

private def box36653_4_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram55_left.bind (run row36653Orientation.signs 8 0xa083a34243804210321040a5408131808150))).map Grid.toRows)
private def box36653_4_gram56_run0 : Option (Grid 11) := box36653_4_gram56_run0Rows.map Grid.ofRows
private theorem box36653_4_gram56_run0_eq : (box36653_4_gram55_left.bind (run row36653Orientation.signs 8 0xa083a34243804210321040a5408131808150)) = box36653_4_gram56_run0 := by decide +kernel

private def box36653_4_gram56_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram56_run0.bind (run row36653Orientation.signs 1 0xa083))).map Grid.toRows)
private def box36653_4_gram56_run8 : Option (Grid 11) := box36653_4_gram56_run8Rows.map Grid.ofRows
private theorem box36653_4_gram56_run8_eq : (box36653_4_gram56_run0.bind (run row36653Orientation.signs 1 0xa083)) = box36653_4_gram56_run8 := by decide +kernel

private theorem box36653_4_gram56_run : box36653_4_gram55_left.bind (run row36653Orientation.signs 9 0xa083a34243804210321040a5408131808150) = box36653_4_gram56_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa083a34243804210321040a5408131808150 box36653_4_gram56_run0_eq (box36653_4_gram56_run8_eq)

def box36653_4_gram56 : Tree 11 := .close 9 0xa083a34243804210321040a5408131808150
private theorem box36653_4_gram56_checked : box36653_4_gram56.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram55_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram56_run (by decide +kernel)

private def box36653_4_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram55_right.bind (run row36653Orientation.signs 5 0x835053a850a8a0855380))).map Grid.toRows)
private def box36653_4_gram57_run0 : Option (Grid 11) := box36653_4_gram57_run0Rows.map Grid.ofRows
private theorem box36653_4_gram57_run0_eq : (box36653_4_gram55_right.bind (run row36653Orientation.signs 5 0x835053a850a8a0855380)) = box36653_4_gram57_run0 := by decide +kernel

private theorem box36653_4_gram57_run : box36653_4_gram55_right.bind (run row36653Orientation.signs 5 0x835053a850a8a0855380) = box36653_4_gram57_run0 :=
  box36653_4_gram57_run0_eq

def box36653_4_gram57 : Tree 11 := .close 5 0x835053a850a8a0855380
private theorem box36653_4_gram57_checked : box36653_4_gram57.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram55_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram57_run (by decide +kernel)

def box36653_4_gram55 : Tree 11 := .split 4 0xa054a052a2858210 5 8 (-170735203596236) box36653_4_gram56 box36653_4_gram57
private theorem box36653_4_gram55_checked : box36653_4_gram55.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram53_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram55_run box36653_4_gram55_left_eq box36653_4_gram55_right_eq box36653_4_gram56_checked box36653_4_gram57_checked

def box36653_4_gram53 : Tree 11 := .split 8 0xa052a285821040515360815021505310 0 8 (119471492268051) box36653_4_gram54 box36653_4_gram55
private theorem box36653_4_gram53_checked : box36653_4_gram53.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram52_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram53_run box36653_4_gram53_left_eq box36653_4_gram53_right_eq box36653_4_gram54_checked box36653_4_gram55_checked

private def box36653_4_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram52_right.bind (run row36653Orientation.signs 2 0x53102150))).map Grid.toRows)
private def box36653_4_gram58_run0 : Option (Grid 11) := box36653_4_gram58_run0Rows.map Grid.ofRows
private theorem box36653_4_gram58_run0_eq : (box36653_4_gram52_right.bind (run row36653Orientation.signs 2 0x53102150)) = box36653_4_gram58_run0 := by decide +kernel

private theorem box36653_4_gram58_run : box36653_4_gram52_right.bind (run row36653Orientation.signs 2 0x53102150) = box36653_4_gram58_run0 :=
  box36653_4_gram58_run0_eq

private def box36653_4_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram58_run0 0 0 0 8 (119471492268051) false).map Grid.toRows)
private def box36653_4_gram58_left : Option (Grid 11) := box36653_4_gram58_leftRows.map Grid.ofRows
private theorem box36653_4_gram58_left_eq : splitChild? row36653Orientation.signs box36653_4_gram58_run0 0 0 0 8 (119471492268051) false = box36653_4_gram58_left := by decide +kernel

private def box36653_4_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram58_run0 0 0 0 8 (119471492268051) true).map Grid.toRows)
private def box36653_4_gram58_right : Option (Grid 11) := box36653_4_gram58_rightRows.map Grid.ofRows
private theorem box36653_4_gram58_right_eq : splitChild? row36653Orientation.signs box36653_4_gram58_run0 0 0 0 8 (119471492268051) true = box36653_4_gram58_right := by decide +kernel

private def box36653_4_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram58_left.bind (run row36653Orientation.signs 4 0xa052a285a0838210))).map Grid.toRows)
private def box36653_4_gram59_run0 : Option (Grid 11) := box36653_4_gram59_run0Rows.map Grid.ofRows
private theorem box36653_4_gram59_run0_eq : (box36653_4_gram58_left.bind (run row36653Orientation.signs 4 0xa052a285a0838210)) = box36653_4_gram59_run0 := by decide +kernel

private theorem box36653_4_gram59_run : box36653_4_gram58_left.bind (run row36653Orientation.signs 4 0xa052a285a0838210) = box36653_4_gram59_run0 :=
  box36653_4_gram59_run0_eq

private def box36653_4_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram59_run0 0 0 5 8 (-170735203596236) false).map Grid.toRows)
private def box36653_4_gram59_left : Option (Grid 11) := box36653_4_gram59_leftRows.map Grid.ofRows
private theorem box36653_4_gram59_left_eq : splitChild? row36653Orientation.signs box36653_4_gram59_run0 0 0 5 8 (-170735203596236) false = box36653_4_gram59_left := by decide +kernel

private def box36653_4_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram59_run0 0 0 5 8 (-170735203596236) true).map Grid.toRows)
private def box36653_4_gram59_right : Option (Grid 11) := box36653_4_gram59_rightRows.map Grid.ofRows
private theorem box36653_4_gram59_right_eq : splitChild? row36653Orientation.signs box36653_4_gram59_run0 0 0 5 8 (-170735203596236) true = box36653_4_gram59_right := by decide +kernel

private def box36653_4_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram59_left.bind (run row36653Orientation.signs 8 0xa650a630a685a054a0836052a321a12065a854a8a386a685a28531808150))).map Grid.toRows)
private def box36653_4_gram60_run0 : Option (Grid 11) := box36653_4_gram60_run0Rows.map Grid.ofRows
private theorem box36653_4_gram60_run0_eq : (box36653_4_gram59_left.bind (run row36653Orientation.signs 8 0xa650a630a685a054a0836052a321a12065a854a8a386a685a28531808150)) = box36653_4_gram60_run0 := by decide +kernel

private def box36653_4_gram60_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram60_run0.bind (run row36653Orientation.signs 7 0xa650a630a685a054a0836052a321))).map Grid.toRows)
private def box36653_4_gram60_run8 : Option (Grid 11) := box36653_4_gram60_run8Rows.map Grid.ofRows
private theorem box36653_4_gram60_run8_eq : (box36653_4_gram60_run0.bind (run row36653Orientation.signs 7 0xa650a630a685a054a0836052a321)) = box36653_4_gram60_run8 := by decide +kernel

private theorem box36653_4_gram60_run : box36653_4_gram59_left.bind (run row36653Orientation.signs 15 0xa650a630a685a054a0836052a321a12065a854a8a386a685a28531808150) = box36653_4_gram60_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0xa650a630a685a054a0836052a321a12065a854a8a386a685a28531808150 box36653_4_gram60_run0_eq (box36653_4_gram60_run8_eq)

def box36653_4_gram60 : Tree 11 := .close 15 0xa650a630a685a054a0836052a321a12065a854a8a386a685a28531808150
private theorem box36653_4_gram60_checked : box36653_4_gram60.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram59_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram60_run (by decide +kernel)

private def box36653_4_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram59_right.bind (run row36653Orientation.signs 2 0xa850a085))).map Grid.toRows)
private def box36653_4_gram61_run0 : Option (Grid 11) := box36653_4_gram61_run0Rows.map Grid.ofRows
private theorem box36653_4_gram61_run0_eq : (box36653_4_gram59_right.bind (run row36653Orientation.signs 2 0xa850a085)) = box36653_4_gram61_run0 := by decide +kernel

private theorem box36653_4_gram61_run : box36653_4_gram59_right.bind (run row36653Orientation.signs 2 0xa850a085) = box36653_4_gram61_run0 :=
  box36653_4_gram61_run0_eq

def box36653_4_gram61 : Tree 11 := .close 2 0xa850a085
private theorem box36653_4_gram61_checked : box36653_4_gram61.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram59_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram61_run (by decide +kernel)

def box36653_4_gram59 : Tree 11 := .split 4 0xa052a285a0838210 5 8 (-170735203596236) box36653_4_gram60 box36653_4_gram61
private theorem box36653_4_gram59_checked : box36653_4_gram59.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram58_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram59_run box36653_4_gram59_left_eq box36653_4_gram59_right_eq box36653_4_gram60_checked box36653_4_gram61_checked

private def box36653_4_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram58_right.bind (run row36653Orientation.signs 8 0xa054a05243804210a285408181508210))).map Grid.toRows)
private def box36653_4_gram62_run0 : Option (Grid 11) := box36653_4_gram62_run0Rows.map Grid.ofRows
private theorem box36653_4_gram62_run0_eq : (box36653_4_gram58_right.bind (run row36653Orientation.signs 8 0xa054a05243804210a285408181508210)) = box36653_4_gram62_run0 := by decide +kernel

private theorem box36653_4_gram62_run : box36653_4_gram58_right.bind (run row36653Orientation.signs 8 0xa054a05243804210a285408181508210) = box36653_4_gram62_run0 :=
  box36653_4_gram62_run0_eq

private def box36653_4_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram62_run0 0 0 5 8 (-170735203596236) false).map Grid.toRows)
private def box36653_4_gram62_left : Option (Grid 11) := box36653_4_gram62_leftRows.map Grid.ofRows
private theorem box36653_4_gram62_left_eq : splitChild? row36653Orientation.signs box36653_4_gram62_run0 0 0 5 8 (-170735203596236) false = box36653_4_gram62_left := by decide +kernel

private def box36653_4_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram62_run0 0 0 5 8 (-170735203596236) true).map Grid.toRows)
private def box36653_4_gram62_right : Option (Grid 11) := box36653_4_gram62_rightRows.map Grid.ofRows
private theorem box36653_4_gram62_right_eq : splitChild? row36653Orientation.signs box36653_4_gram62_run0 0 0 5 8 (-170735203596236) true = box36653_4_gram62_right := by decide +kernel

private def box36653_4_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram62_left.bind (run row36653Orientation.signs 8 0xa054a083a36054a8a386a68560526580))).map Grid.toRows)
private def box36653_4_gram63_run0 : Option (Grid 11) := box36653_4_gram63_run0Rows.map Grid.ofRows
private theorem box36653_4_gram63_run0_eq : (box36653_4_gram62_left.bind (run row36653Orientation.signs 8 0xa054a083a36054a8a386a68560526580)) = box36653_4_gram63_run0 := by decide +kernel

private theorem box36653_4_gram63_run : box36653_4_gram62_left.bind (run row36653Orientation.signs 8 0xa054a083a36054a8a386a68560526580) = box36653_4_gram63_run0 :=
  box36653_4_gram63_run0_eq

def box36653_4_gram63 : Tree 11 := .close 8 0xa054a083a36054a8a386a68560526580
private theorem box36653_4_gram63_checked : box36653_4_gram63.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram62_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram63_run (by decide +kernel)

private def box36653_4_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram62_right.bind (run row36653Orientation.signs 8 0xa0636053a051a65063506530a12053a8a083a342536032604286605265a864a8a685a285))).map Grid.toRows)
private def box36653_4_gram64_run0 : Option (Grid 11) := box36653_4_gram64_run0Rows.map Grid.ofRows
private theorem box36653_4_gram64_run0_eq : (box36653_4_gram62_right.bind (run row36653Orientation.signs 8 0xa0636053a051a65063506530a12053a8a083a342536032604286605265a864a8a685a285)) = box36653_4_gram64_run0 := by decide +kernel

private def box36653_4_gram64_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram64_run0.bind (run row36653Orientation.signs 8 0xa0636053a051a65063506530a12053a8a083a342))).map Grid.toRows)
private def box36653_4_gram64_run8 : Option (Grid 11) := box36653_4_gram64_run8Rows.map Grid.ofRows
private theorem box36653_4_gram64_run8_eq : (box36653_4_gram64_run0.bind (run row36653Orientation.signs 8 0xa0636053a051a65063506530a12053a8a083a342)) = box36653_4_gram64_run8 := by decide +kernel

private def box36653_4_gram64_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram64_run8.bind (run row36653Orientation.signs 2 0xa0636053))).map Grid.toRows)
private def box36653_4_gram64_run16 : Option (Grid 11) := box36653_4_gram64_run16Rows.map Grid.ofRows
private theorem box36653_4_gram64_run16_eq : (box36653_4_gram64_run8.bind (run row36653Orientation.signs 2 0xa0636053)) = box36653_4_gram64_run16 := by decide +kernel

private theorem box36653_4_gram64_run : box36653_4_gram62_right.bind (run row36653Orientation.signs 18 0xa0636053a051a65063506530a12053a8a083a342536032604286605265a864a8a685a285) = box36653_4_gram64_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0xa0636053a051a65063506530a12053a8a083a342536032604286605265a864a8a685a285 box36653_4_gram64_run0_eq (run_from_eq row36653Orientation.signs 8 2 0xa0636053a051a65063506530a12053a8a083a342 box36653_4_gram64_run8_eq (box36653_4_gram64_run16_eq))

def box36653_4_gram64 : Tree 11 := .close 18 0xa0636053a051a65063506530a12053a8a083a342536032604286605265a864a8a685a285
private theorem box36653_4_gram64_checked : box36653_4_gram64.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram62_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram64_run (by decide +kernel)

def box36653_4_gram62 : Tree 11 := .split 8 0xa054a05243804210a285408181508210 5 8 (-170735203596236) box36653_4_gram63 box36653_4_gram64
private theorem box36653_4_gram62_checked : box36653_4_gram62.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram58_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram62_run box36653_4_gram62_left_eq box36653_4_gram62_right_eq box36653_4_gram63_checked box36653_4_gram64_checked

def box36653_4_gram58 : Tree 11 := .split 2 0x53102150 0 8 (119471492268051) box36653_4_gram59 box36653_4_gram62
private theorem box36653_4_gram58_checked : box36653_4_gram58.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram52_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram58_run box36653_4_gram58_left_eq box36653_4_gram58_right_eq box36653_4_gram59_checked box36653_4_gram62_checked

def box36653_4_gram52 : Tree 11 := .split 6 0xa1546052318065a854a881a5 0 5 (68207780939866) box36653_4_gram53 box36653_4_gram58
private theorem box36653_4_gram52_checked : box36653_4_gram52.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram51_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram52_run box36653_4_gram52_left_eq box36653_4_gram52_right_eq box36653_4_gram53_checked box36653_4_gram58_checked

private theorem box36653_4_gram65_run : box36653_4_gram51_right.bind (run row36653Orientation.signs 0 0x0) = box36653_4_gram51_right :=
  run_from_zero row36653Orientation.signs 0 box36653_4_gram51_right

private def box36653_4_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram51_right 0 0 0 5 (68207780939866) false).map Grid.toRows)
private def box36653_4_gram65_left : Option (Grid 11) := box36653_4_gram65_leftRows.map Grid.ofRows
private theorem box36653_4_gram65_left_eq : splitChild? row36653Orientation.signs box36653_4_gram51_right 0 0 0 5 (68207780939866) false = box36653_4_gram65_left := by decide +kernel

private def box36653_4_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram51_right 0 0 0 5 (68207780939866) true).map Grid.toRows)
private def box36653_4_gram65_right : Option (Grid 11) := box36653_4_gram65_rightRows.map Grid.ofRows
private theorem box36653_4_gram65_right_eq : splitChild? row36653Orientation.signs box36653_4_gram51_right 0 0 0 5 (68207780939866) true = box36653_4_gram65_right := by decide +kernel

private theorem box36653_4_gram66_run : box36653_4_gram65_left.bind (run row36653Orientation.signs 0 0x0) = box36653_4_gram65_left :=
  run_from_zero row36653Orientation.signs 0 box36653_4_gram65_left

private def box36653_4_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram65_left 0 0 5 8 (-119471492268052) false).map Grid.toRows)
private def box36653_4_gram66_left : Option (Grid 11) := box36653_4_gram66_leftRows.map Grid.ofRows
private theorem box36653_4_gram66_left_eq : splitChild? row36653Orientation.signs box36653_4_gram65_left 0 0 5 8 (-119471492268052) false = box36653_4_gram66_left := by decide +kernel

private def box36653_4_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram65_left 0 0 5 8 (-119471492268052) true).map Grid.toRows)
private def box36653_4_gram66_right : Option (Grid 11) := box36653_4_gram66_rightRows.map Grid.ofRows
private theorem box36653_4_gram66_right_eq : splitChild? row36653Orientation.signs box36653_4_gram65_left 0 0 5 8 (-119471492268052) true = box36653_4_gram66_right := by decide +kernel

private def box36653_4_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram66_left.bind (run row36653Orientation.signs 5 0x80a5a085a052a2858250))).map Grid.toRows)
private def box36653_4_gram67_run0 : Option (Grid 11) := box36653_4_gram67_run0Rows.map Grid.ofRows
private theorem box36653_4_gram67_run0_eq : (box36653_4_gram66_left.bind (run row36653Orientation.signs 5 0x80a5a085a052a2858250)) = box36653_4_gram67_run0 := by decide +kernel

private theorem box36653_4_gram67_run : box36653_4_gram66_left.bind (run row36653Orientation.signs 5 0x80a5a085a052a2858250) = box36653_4_gram67_run0 :=
  box36653_4_gram67_run0_eq

def box36653_4_gram67 : Tree 11 := .close 5 0x80a5a085a052a2858250
private theorem box36653_4_gram67_checked : box36653_4_gram67.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram66_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram67_run (by decide +kernel)

private def box36653_4_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram66_right.bind (run row36653Orientation.signs 5 0x80a5a085a052a2858250))).map Grid.toRows)
private def box36653_4_gram68_run0 : Option (Grid 11) := box36653_4_gram68_run0Rows.map Grid.ofRows
private theorem box36653_4_gram68_run0_eq : (box36653_4_gram66_right.bind (run row36653Orientation.signs 5 0x80a5a085a052a2858250)) = box36653_4_gram68_run0 := by decide +kernel

private theorem box36653_4_gram68_run : box36653_4_gram66_right.bind (run row36653Orientation.signs 5 0x80a5a085a052a2858250) = box36653_4_gram68_run0 :=
  box36653_4_gram68_run0_eq

def box36653_4_gram68 : Tree 11 := .close 5 0x80a5a085a052a2858250
private theorem box36653_4_gram68_checked : box36653_4_gram68.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram66_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram68_run (by decide +kernel)

def box36653_4_gram66 : Tree 11 := .split 0 0x0 5 8 (-119471492268052) box36653_4_gram67 box36653_4_gram68
private theorem box36653_4_gram66_checked : box36653_4_gram66.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram65_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram66_run box36653_4_gram66_left_eq box36653_4_gram66_right_eq box36653_4_gram67_checked box36653_4_gram68_checked

private def box36653_4_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram65_right.bind (run row36653Orientation.signs 3 0x821081502150))).map Grid.toRows)
private def box36653_4_gram69_run0 : Option (Grid 11) := box36653_4_gram69_run0Rows.map Grid.ofRows
private theorem box36653_4_gram69_run0_eq : (box36653_4_gram65_right.bind (run row36653Orientation.signs 3 0x821081502150)) = box36653_4_gram69_run0 := by decide +kernel

private theorem box36653_4_gram69_run : box36653_4_gram65_right.bind (run row36653Orientation.signs 3 0x821081502150) = box36653_4_gram69_run0 :=
  box36653_4_gram69_run0_eq

private def box36653_4_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram69_run0 0 0 5 8 (-119471492268052) false).map Grid.toRows)
private def box36653_4_gram69_left : Option (Grid 11) := box36653_4_gram69_leftRows.map Grid.ofRows
private theorem box36653_4_gram69_left_eq : splitChild? row36653Orientation.signs box36653_4_gram69_run0 0 0 5 8 (-119471492268052) false = box36653_4_gram69_left := by decide +kernel

private def box36653_4_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram69_run0 0 0 5 8 (-119471492268052) true).map Grid.toRows)
private def box36653_4_gram69_right : Option (Grid 11) := box36653_4_gram69_rightRows.map Grid.ofRows
private theorem box36653_4_gram69_right_eq : splitChild? row36653Orientation.signs box36653_4_gram69_run0 0 0 5 8 (-119471492268052) true = box36653_4_gram69_right := by decide +kernel

private def box36653_4_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram69_left.bind (run row36653Orientation.signs 3 0xa052a2858250))).map Grid.toRows)
private def box36653_4_gram70_run0 : Option (Grid 11) := box36653_4_gram70_run0Rows.map Grid.ofRows
private theorem box36653_4_gram70_run0_eq : (box36653_4_gram69_left.bind (run row36653Orientation.signs 3 0xa052a2858250)) = box36653_4_gram70_run0 := by decide +kernel

private theorem box36653_4_gram70_run : box36653_4_gram69_left.bind (run row36653Orientation.signs 3 0xa052a2858250) = box36653_4_gram70_run0 :=
  box36653_4_gram70_run0_eq

private def box36653_4_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram70_run0 0 0 0 8 (119471492268051) false).map Grid.toRows)
private def box36653_4_gram70_left : Option (Grid 11) := box36653_4_gram70_leftRows.map Grid.ofRows
private theorem box36653_4_gram70_left_eq : splitChild? row36653Orientation.signs box36653_4_gram70_run0 0 0 0 8 (119471492268051) false = box36653_4_gram70_left := by decide +kernel

private def box36653_4_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram70_run0 0 0 0 8 (119471492268051) true).map Grid.toRows)
private def box36653_4_gram70_right : Option (Grid 11) := box36653_4_gram70_rightRows.map Grid.ofRows
private theorem box36653_4_gram70_right_eq : splitChild? row36653Orientation.signs box36653_4_gram70_run0 0 0 0 8 (119471492268051) true = box36653_4_gram70_right := by decide +kernel

private def box36653_4_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram70_left.bind (run row36653Orientation.signs 3 0x80a5a085a083))).map Grid.toRows)
private def box36653_4_gram71_run0 : Option (Grid 11) := box36653_4_gram71_run0Rows.map Grid.ofRows
private theorem box36653_4_gram71_run0_eq : (box36653_4_gram70_left.bind (run row36653Orientation.signs 3 0x80a5a085a083)) = box36653_4_gram71_run0 := by decide +kernel

private theorem box36653_4_gram71_run : box36653_4_gram70_left.bind (run row36653Orientation.signs 3 0x80a5a085a083) = box36653_4_gram71_run0 :=
  box36653_4_gram71_run0_eq

def box36653_4_gram71 : Tree 11 := .close 3 0x80a5a085a083
private theorem box36653_4_gram71_checked : box36653_4_gram71.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram70_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram71_run (by decide +kernel)

private def box36653_4_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram70_right.bind (run row36653Orientation.signs 8 0x50a880a5a083a321a1803180326081502150a12060a850a8a285a085a0838210))).map Grid.toRows)
private def box36653_4_gram72_run0 : Option (Grid 11) := box36653_4_gram72_run0Rows.map Grid.ofRows
private theorem box36653_4_gram72_run0_eq : (box36653_4_gram70_right.bind (run row36653Orientation.signs 8 0x50a880a5a083a321a1803180326081502150a12060a850a8a285a085a0838210)) = box36653_4_gram72_run0 := by decide +kernel

private def box36653_4_gram72_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram72_run0.bind (run row36653Orientation.signs 8 0x50a880a5a083a321a180318032608150))).map Grid.toRows)
private def box36653_4_gram72_run8 : Option (Grid 11) := box36653_4_gram72_run8Rows.map Grid.ofRows
private theorem box36653_4_gram72_run8_eq : (box36653_4_gram72_run0.bind (run row36653Orientation.signs 8 0x50a880a5a083a321a180318032608150)) = box36653_4_gram72_run8 := by decide +kernel

private theorem box36653_4_gram72_run : box36653_4_gram70_right.bind (run row36653Orientation.signs 16 0x50a880a5a083a321a1803180326081502150a12060a850a8a285a085a0838210) = box36653_4_gram72_run8 :=
  run_from_eq row36653Orientation.signs 8 8 0x50a880a5a083a321a1803180326081502150a12060a850a8a285a085a0838210 box36653_4_gram72_run0_eq (box36653_4_gram72_run8_eq)

def box36653_4_gram72 : Tree 11 := .close 16 0x50a880a5a083a321a1803180326081502150a12060a850a8a285a085a0838210
private theorem box36653_4_gram72_checked : box36653_4_gram72.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram70_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram72_run (by decide +kernel)

def box36653_4_gram70 : Tree 11 := .split 3 0xa052a2858250 0 8 (119471492268051) box36653_4_gram71 box36653_4_gram72
private theorem box36653_4_gram70_checked : box36653_4_gram70.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram69_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram70_run box36653_4_gram70_left_eq box36653_4_gram70_right_eq box36653_4_gram71_checked box36653_4_gram72_checked

private def box36653_4_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram69_right.bind (run row36653Orientation.signs 8 0x53a0a3805380531050a880a5a085a083318080a5a085a052a28582108150))).map Grid.toRows)
private def box36653_4_gram73_run0 : Option (Grid 11) := box36653_4_gram73_run0Rows.map Grid.ofRows
private theorem box36653_4_gram73_run0_eq : (box36653_4_gram69_right.bind (run row36653Orientation.signs 8 0x53a0a3805380531050a880a5a085a083318080a5a085a052a28582108150)) = box36653_4_gram73_run0 := by decide +kernel

private def box36653_4_gram73_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram73_run0.bind (run row36653Orientation.signs 7 0x53a0a3805380531050a880a5a085))).map Grid.toRows)
private def box36653_4_gram73_run8 : Option (Grid 11) := box36653_4_gram73_run8Rows.map Grid.ofRows
private theorem box36653_4_gram73_run8_eq : (box36653_4_gram73_run0.bind (run row36653Orientation.signs 7 0x53a0a3805380531050a880a5a085)) = box36653_4_gram73_run8 := by decide +kernel

private theorem box36653_4_gram73_run : box36653_4_gram69_right.bind (run row36653Orientation.signs 15 0x53a0a3805380531050a880a5a085a083318080a5a085a052a28582108150) = box36653_4_gram73_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x53a0a3805380531050a880a5a085a083318080a5a085a052a28582108150 box36653_4_gram73_run0_eq (box36653_4_gram73_run8_eq)

def box36653_4_gram73 : Tree 11 := .close 15 0x53a0a3805380531050a880a5a085a083318080a5a085a052a28582108150
private theorem box36653_4_gram73_checked : box36653_4_gram73.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram69_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram73_run (by decide +kernel)

def box36653_4_gram69 : Tree 11 := .split 3 0x821081502150 5 8 (-119471492268052) box36653_4_gram70 box36653_4_gram73
private theorem box36653_4_gram69_checked : box36653_4_gram69.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram65_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram69_run box36653_4_gram69_left_eq box36653_4_gram69_right_eq box36653_4_gram70_checked box36653_4_gram73_checked

def box36653_4_gram65 : Tree 11 := .split 0 0x0 0 5 (68207780939866) box36653_4_gram66 box36653_4_gram69
private theorem box36653_4_gram65_checked : box36653_4_gram65.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram51_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram65_run box36653_4_gram65_left_eq box36653_4_gram65_right_eq box36653_4_gram66_checked box36653_4_gram69_checked

def box36653_4_gram51 : Tree 11 := .split 1 0xa083 5 8 (-145103347932144) box36653_4_gram52 box36653_4_gram65
private theorem box36653_4_gram51_checked : box36653_4_gram51.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram50_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram51_run box36653_4_gram51_left_eq box36653_4_gram51_right_eq box36653_4_gram52_checked box36653_4_gram65_checked

private def box36653_4_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram50_right.bind (run row36653Orientation.signs 6 0x408343806083408381308210))).map Grid.toRows)
private def box36653_4_gram74_run0 : Option (Grid 11) := box36653_4_gram74_run0Rows.map Grid.ofRows
private theorem box36653_4_gram74_run0_eq : (box36653_4_gram50_right.bind (run row36653Orientation.signs 6 0x408343806083408381308210)) = box36653_4_gram74_run0 := by decide +kernel

private theorem box36653_4_gram74_run : box36653_4_gram50_right.bind (run row36653Orientation.signs 6 0x408343806083408381308210) = box36653_4_gram74_run0 :=
  box36653_4_gram74_run0_eq

private def box36653_4_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram74_run0 0 0 5 8 (-145103347932144) false).map Grid.toRows)
private def box36653_4_gram74_left : Option (Grid 11) := box36653_4_gram74_leftRows.map Grid.ofRows
private theorem box36653_4_gram74_left_eq : splitChild? row36653Orientation.signs box36653_4_gram74_run0 0 0 5 8 (-145103347932144) false = box36653_4_gram74_left := by decide +kernel

private def box36653_4_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram74_run0 0 0 5 8 (-145103347932144) true).map Grid.toRows)
private def box36653_4_gram74_right : Option (Grid 11) := box36653_4_gram74_rightRows.map Grid.ofRows
private theorem box36653_4_gram74_right_eq : splitChild? row36653Orientation.signs box36653_4_gram74_run0 0 0 5 8 (-145103347932144) true = box36653_4_gram74_right := by decide +kernel

private def box36653_4_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram74_left.bind (run row36653Orientation.signs 8 0xa052a685a285318065a854a882a581a5))).map Grid.toRows)
private def box36653_4_gram75_run0 : Option (Grid 11) := box36653_4_gram75_run0Rows.map Grid.ofRows
private theorem box36653_4_gram75_run0_eq : (box36653_4_gram74_left.bind (run row36653Orientation.signs 8 0xa052a685a285318065a854a882a581a5)) = box36653_4_gram75_run0 := by decide +kernel

private theorem box36653_4_gram75_run : box36653_4_gram74_left.bind (run row36653Orientation.signs 8 0xa052a685a285318065a854a882a581a5) = box36653_4_gram75_run0 :=
  box36653_4_gram75_run0_eq

private def box36653_4_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram75_run0 0 0 0 5 (68207780939866) false).map Grid.toRows)
private def box36653_4_gram75_left : Option (Grid 11) := box36653_4_gram75_leftRows.map Grid.ofRows
private theorem box36653_4_gram75_left_eq : splitChild? row36653Orientation.signs box36653_4_gram75_run0 0 0 0 5 (68207780939866) false = box36653_4_gram75_left := by decide +kernel

private def box36653_4_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram75_run0 0 0 0 5 (68207780939866) true).map Grid.toRows)
private def box36653_4_gram75_right : Option (Grid 11) := box36653_4_gram75_rightRows.map Grid.ofRows
private theorem box36653_4_gram75_right_eq : splitChild? row36653Orientation.signs box36653_4_gram75_run0 0 0 0 5 (68207780939866) true = box36653_4_gram75_right := by decide +kernel

private def box36653_4_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram75_left.bind (run row36653Orientation.signs 8 0xa285821042103210a0546152a05231805360815021505310))).map Grid.toRows)
private def box36653_4_gram76_run0 : Option (Grid 11) := box36653_4_gram76_run0Rows.map Grid.ofRows
private theorem box36653_4_gram76_run0_eq : (box36653_4_gram75_left.bind (run row36653Orientation.signs 8 0xa285821042103210a0546152a05231805360815021505310)) = box36653_4_gram76_run0 := by decide +kernel

private def box36653_4_gram76_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram76_run0.bind (run row36653Orientation.signs 4 0xa285821042103210))).map Grid.toRows)
private def box36653_4_gram76_run8 : Option (Grid 11) := box36653_4_gram76_run8Rows.map Grid.ofRows
private theorem box36653_4_gram76_run8_eq : (box36653_4_gram76_run0.bind (run row36653Orientation.signs 4 0xa285821042103210)) = box36653_4_gram76_run8 := by decide +kernel

private theorem box36653_4_gram76_run : box36653_4_gram75_left.bind (run row36653Orientation.signs 12 0xa285821042103210a0546152a05231805360815021505310) = box36653_4_gram76_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0xa285821042103210a0546152a05231805360815021505310 box36653_4_gram76_run0_eq (box36653_4_gram76_run8_eq)

private def box36653_4_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram76_run8 0 0 0 8 (170735203596235) false).map Grid.toRows)
private def box36653_4_gram76_left : Option (Grid 11) := box36653_4_gram76_leftRows.map Grid.ofRows
private theorem box36653_4_gram76_left_eq : splitChild? row36653Orientation.signs box36653_4_gram76_run8 0 0 0 8 (170735203596235) false = box36653_4_gram76_left := by decide +kernel

private def box36653_4_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram76_run8 0 0 0 8 (170735203596235) true).map Grid.toRows)
private def box36653_4_gram76_right : Option (Grid 11) := box36653_4_gram76_rightRows.map Grid.ofRows
private theorem box36653_4_gram76_right_eq : splitChild? row36653Orientation.signs box36653_4_gram76_run8 0 0 0 8 (170735203596235) true = box36653_4_gram76_right := by decide +kernel

private def box36653_4_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram76_left.bind (run row36653Orientation.signs 8 0xa543534254a0a380a3606350435065305410421053a860a840a5a083a34232104286a28564314380318081508210))).map Grid.toRows)
private def box36653_4_gram77_run0 : Option (Grid 11) := box36653_4_gram77_run0Rows.map Grid.ofRows
private theorem box36653_4_gram77_run0_eq : (box36653_4_gram76_left.bind (run row36653Orientation.signs 8 0xa543534254a0a380a3606350435065305410421053a860a840a5a083a34232104286a28564314380318081508210)) = box36653_4_gram77_run0 := by decide +kernel

private def box36653_4_gram77_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram77_run0.bind (run row36653Orientation.signs 8 0xa543534254a0a380a3606350435065305410421053a860a840a5a083a342))).map Grid.toRows)
private def box36653_4_gram77_run8 : Option (Grid 11) := box36653_4_gram77_run8Rows.map Grid.ofRows
private theorem box36653_4_gram77_run8_eq : (box36653_4_gram77_run0.bind (run row36653Orientation.signs 8 0xa543534254a0a380a3606350435065305410421053a860a840a5a083a342)) = box36653_4_gram77_run8 := by decide +kernel

private def box36653_4_gram77_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram77_run8.bind (run row36653Orientation.signs 7 0xa543534254a0a380a36063504350))).map Grid.toRows)
private def box36653_4_gram77_run16 : Option (Grid 11) := box36653_4_gram77_run16Rows.map Grid.ofRows
private theorem box36653_4_gram77_run16_eq : (box36653_4_gram77_run8.bind (run row36653Orientation.signs 7 0xa543534254a0a380a36063504350)) = box36653_4_gram77_run16 := by decide +kernel

private theorem box36653_4_gram77_run : box36653_4_gram76_left.bind (run row36653Orientation.signs 23 0xa543534254a0a380a3606350435065305410421053a860a840a5a083a34232104286a28564314380318081508210) = box36653_4_gram77_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0xa543534254a0a380a3606350435065305410421053a860a840a5a083a34232104286a28564314380318081508210 box36653_4_gram77_run0_eq (run_from_eq row36653Orientation.signs 8 7 0xa543534254a0a380a3606350435065305410421053a860a840a5a083a342 box36653_4_gram77_run8_eq (box36653_4_gram77_run16_eq))

def box36653_4_gram77 : Tree 11 := .close 23 0xa543534254a0a380a3606350435065305410421053a860a840a5a083a34232104286a28564314380318081508210
private theorem box36653_4_gram77_checked : box36653_4_gram77.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram76_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram77_run (by decide +kernel)

private def box36653_4_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram76_right.bind (run row36653Orientation.signs 8 0x321032a831a553a4a354a254a154a16354314380536031606350821053a860a84286a68540856184a083a342438164314231658043803180815081308210))).map Grid.toRows)
private def box36653_4_gram78_run0 : Option (Grid 11) := box36653_4_gram78_run0Rows.map Grid.ofRows
private theorem box36653_4_gram78_run0_eq : (box36653_4_gram76_right.bind (run row36653Orientation.signs 8 0x321032a831a553a4a354a254a154a16354314380536031606350821053a860a84286a68540856184a083a342438164314231658043803180815081308210)) = box36653_4_gram78_run0 := by decide +kernel

private def box36653_4_gram78_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram78_run0.bind (run row36653Orientation.signs 8 0x321032a831a553a4a354a254a154a16354314380536031606350821053a860a84286a68540856184a083a3424381))).map Grid.toRows)
private def box36653_4_gram78_run8 : Option (Grid 11) := box36653_4_gram78_run8Rows.map Grid.ofRows
private theorem box36653_4_gram78_run8_eq : (box36653_4_gram78_run0.bind (run row36653Orientation.signs 8 0x321032a831a553a4a354a254a154a16354314380536031606350821053a860a84286a68540856184a083a3424381)) = box36653_4_gram78_run8 := by decide +kernel

private def box36653_4_gram78_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram78_run8.bind (run row36653Orientation.signs 8 0x321032a831a553a4a354a254a154a16354314380536031606350821053a8))).map Grid.toRows)
private def box36653_4_gram78_run16 : Option (Grid 11) := box36653_4_gram78_run16Rows.map Grid.ofRows
private theorem box36653_4_gram78_run16_eq : (box36653_4_gram78_run8.bind (run row36653Orientation.signs 8 0x321032a831a553a4a354a254a154a16354314380536031606350821053a8)) = box36653_4_gram78_run16 := by decide +kernel

private def box36653_4_gram78_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram78_run16.bind (run row36653Orientation.signs 7 0x321032a831a553a4a354a254a154))).map Grid.toRows)
private def box36653_4_gram78_run24 : Option (Grid 11) := box36653_4_gram78_run24Rows.map Grid.ofRows
private theorem box36653_4_gram78_run24_eq : (box36653_4_gram78_run16.bind (run row36653Orientation.signs 7 0x321032a831a553a4a354a254a154)) = box36653_4_gram78_run24 := by decide +kernel

private theorem box36653_4_gram78_run : box36653_4_gram76_right.bind (run row36653Orientation.signs 31 0x321032a831a553a4a354a254a154a16354314380536031606350821053a860a84286a68540856184a083a342438164314231658043803180815081308210) = box36653_4_gram78_run24 :=
  run_from_eq row36653Orientation.signs 8 23 0x321032a831a553a4a354a254a154a16354314380536031606350821053a860a84286a68540856184a083a342438164314231658043803180815081308210 box36653_4_gram78_run0_eq (run_from_eq row36653Orientation.signs 8 15 0x321032a831a553a4a354a254a154a16354314380536031606350821053a860a84286a68540856184a083a3424381 box36653_4_gram78_run8_eq (run_from_eq row36653Orientation.signs 8 7 0x321032a831a553a4a354a254a154a16354314380536031606350821053a8 box36653_4_gram78_run16_eq (box36653_4_gram78_run24_eq)))

def box36653_4_gram78 : Tree 11 := .close 31 0x321032a831a553a4a354a254a154a16354314380536031606350821053a860a84286a68540856184a083a342438164314231658043803180815081308210
private theorem box36653_4_gram78_checked : box36653_4_gram78.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram76_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram78_run (by decide +kernel)

def box36653_4_gram76 : Tree 11 := .split 12 0xa285821042103210a0546152a05231805360815021505310 0 8 (170735203596235) box36653_4_gram77 box36653_4_gram78
private theorem box36653_4_gram76_checked : box36653_4_gram76.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram75_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram76_run box36653_4_gram76_left_eq box36653_4_gram76_right_eq box36653_4_gram77_checked box36653_4_gram78_checked

private def box36653_4_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram75_right.bind (run row36653Orientation.signs 8 0x4286a28532605310821042104085618461526052658081502150))).map Grid.toRows)
private def box36653_4_gram79_run0 : Option (Grid 11) := box36653_4_gram79_run0Rows.map Grid.ofRows
private theorem box36653_4_gram79_run0_eq : (box36653_4_gram75_right.bind (run row36653Orientation.signs 8 0x4286a28532605310821042104085618461526052658081502150)) = box36653_4_gram79_run0 := by decide +kernel

private def box36653_4_gram79_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram79_run0.bind (run row36653Orientation.signs 5 0x4286a285326053108210))).map Grid.toRows)
private def box36653_4_gram79_run8 : Option (Grid 11) := box36653_4_gram79_run8Rows.map Grid.ofRows
private theorem box36653_4_gram79_run8_eq : (box36653_4_gram79_run0.bind (run row36653Orientation.signs 5 0x4286a285326053108210)) = box36653_4_gram79_run8 := by decide +kernel

private theorem box36653_4_gram79_run : box36653_4_gram75_right.bind (run row36653Orientation.signs 13 0x4286a28532605310821042104085618461526052658081502150) = box36653_4_gram79_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x4286a28532605310821042104085618461526052658081502150 box36653_4_gram79_run0_eq (box36653_4_gram79_run8_eq)

private def box36653_4_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram79_run8 0 0 0 8 (170735203596235) false).map Grid.toRows)
private def box36653_4_gram79_left : Option (Grid 11) := box36653_4_gram79_leftRows.map Grid.ofRows
private theorem box36653_4_gram79_left_eq : splitChild? row36653Orientation.signs box36653_4_gram79_run8 0 0 0 8 (170735203596235) false = box36653_4_gram79_left := by decide +kernel

private def box36653_4_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram79_run8 0 0 0 8 (170735203596235) true).map Grid.toRows)
private def box36653_4_gram79_right : Option (Grid 11) := box36653_4_gram79_rightRows.map Grid.ofRows
private theorem box36653_4_gram79_right_eq : splitChild? row36653Orientation.signs box36653_4_gram79_run8 0 0 0 8 (170735203596235) true = box36653_4_gram79_right := by decide +kernel

private def box36653_4_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram79_left.bind (run row36653Orientation.signs 8 0xa45354a0536063504350541053a840a5a083a34253604286643143803180))).map Grid.toRows)
private def box36653_4_gram80_run0 : Option (Grid 11) := box36653_4_gram80_run0Rows.map Grid.ofRows
private theorem box36653_4_gram80_run0_eq : (box36653_4_gram79_left.bind (run row36653Orientation.signs 8 0xa45354a0536063504350541053a840a5a083a34253604286643143803180)) = box36653_4_gram80_run0 := by decide +kernel

private def box36653_4_gram80_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram80_run0.bind (run row36653Orientation.signs 7 0xa45354a0536063504350541053a8))).map Grid.toRows)
private def box36653_4_gram80_run8 : Option (Grid 11) := box36653_4_gram80_run8Rows.map Grid.ofRows
private theorem box36653_4_gram80_run8_eq : (box36653_4_gram80_run0.bind (run row36653Orientation.signs 7 0xa45354a0536063504350541053a8)) = box36653_4_gram80_run8 := by decide +kernel

private theorem box36653_4_gram80_run : box36653_4_gram79_left.bind (run row36653Orientation.signs 15 0xa45354a0536063504350541053a840a5a083a34253604286643143803180) = box36653_4_gram80_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0xa45354a0536063504350541053a840a5a083a34253604286643143803180 box36653_4_gram80_run0_eq (box36653_4_gram80_run8_eq)

def box36653_4_gram80 : Tree 11 := .close 15 0xa45354a0536063504350541053a840a5a083a34253604286643143803180
private theorem box36653_4_gram80_checked : box36653_4_gram80.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram79_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram80_run (by decide +kernel)

private def box36653_4_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram79_right.bind (run row36653Orientation.signs 8 0xa15454a3a1634381a361543143805360316053a8a6854085618461526052a3424381643165804380318081508130))).map Grid.toRows)
private def box36653_4_gram81_run0 : Option (Grid 11) := box36653_4_gram81_run0Rows.map Grid.ofRows
private theorem box36653_4_gram81_run0_eq : (box36653_4_gram79_right.bind (run row36653Orientation.signs 8 0xa15454a3a1634381a361543143805360316053a8a6854085618461526052a3424381643165804380318081508130)) = box36653_4_gram81_run0 := by decide +kernel

private def box36653_4_gram81_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram81_run0.bind (run row36653Orientation.signs 8 0xa15454a3a1634381a361543143805360316053a8a6854085618461526052))).map Grid.toRows)
private def box36653_4_gram81_run8 : Option (Grid 11) := box36653_4_gram81_run8Rows.map Grid.ofRows
private theorem box36653_4_gram81_run8_eq : (box36653_4_gram81_run0.bind (run row36653Orientation.signs 8 0xa15454a3a1634381a361543143805360316053a8a6854085618461526052)) = box36653_4_gram81_run8 := by decide +kernel

private def box36653_4_gram81_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram81_run8.bind (run row36653Orientation.signs 7 0xa15454a3a1634381a36154314380))).map Grid.toRows)
private def box36653_4_gram81_run16 : Option (Grid 11) := box36653_4_gram81_run16Rows.map Grid.ofRows
private theorem box36653_4_gram81_run16_eq : (box36653_4_gram81_run8.bind (run row36653Orientation.signs 7 0xa15454a3a1634381a36154314380)) = box36653_4_gram81_run16 := by decide +kernel

private theorem box36653_4_gram81_run : box36653_4_gram79_right.bind (run row36653Orientation.signs 23 0xa15454a3a1634381a361543143805360316053a8a6854085618461526052a3424381643165804380318081508130) = box36653_4_gram81_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0xa15454a3a1634381a361543143805360316053a8a6854085618461526052a3424381643165804380318081508130 box36653_4_gram81_run0_eq (run_from_eq row36653Orientation.signs 8 7 0xa15454a3a1634381a361543143805360316053a8a6854085618461526052 box36653_4_gram81_run8_eq (box36653_4_gram81_run16_eq))

def box36653_4_gram81 : Tree 11 := .close 23 0xa15454a3a1634381a361543143805360316053a8a6854085618461526052a3424381643165804380318081508130
private theorem box36653_4_gram81_checked : box36653_4_gram81.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram79_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram81_run (by decide +kernel)

def box36653_4_gram79 : Tree 11 := .split 13 0x4286a28532605310821042104085618461526052658081502150 0 8 (170735203596235) box36653_4_gram80 box36653_4_gram81
private theorem box36653_4_gram79_checked : box36653_4_gram79.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram75_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram79_run box36653_4_gram79_left_eq box36653_4_gram79_right_eq box36653_4_gram80_checked box36653_4_gram81_checked

def box36653_4_gram75 : Tree 11 := .split 8 0xa052a685a285318065a854a882a581a5 0 5 (68207780939866) box36653_4_gram76 box36653_4_gram79
private theorem box36653_4_gram75_checked : box36653_4_gram75.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram74_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram75_run box36653_4_gram75_left_eq box36653_4_gram75_right_eq box36653_4_gram76_checked box36653_4_gram79_checked

private theorem box36653_4_gram82_run : box36653_4_gram74_right.bind (run row36653Orientation.signs 0 0x0) = box36653_4_gram74_right :=
  run_from_zero row36653Orientation.signs 0 box36653_4_gram74_right

private def box36653_4_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram74_right 0 0 0 5 (68207780939866) false).map Grid.toRows)
private def box36653_4_gram82_left : Option (Grid 11) := box36653_4_gram82_leftRows.map Grid.ofRows
private theorem box36653_4_gram82_left_eq : splitChild? row36653Orientation.signs box36653_4_gram74_right 0 0 0 5 (68207780939866) false = box36653_4_gram82_left := by decide +kernel

private def box36653_4_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram74_right 0 0 0 5 (68207780939866) true).map Grid.toRows)
private def box36653_4_gram82_right : Option (Grid 11) := box36653_4_gram82_rightRows.map Grid.ofRows
private theorem box36653_4_gram82_right_eq : splitChild? row36653Orientation.signs box36653_4_gram74_right 0 0 0 5 (68207780939866) true = box36653_4_gram82_right := by decide +kernel

private def box36653_4_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram82_left.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_4_gram83_run0 : Option (Grid 11) := box36653_4_gram83_run0Rows.map Grid.ofRows
private theorem box36653_4_gram83_run0_eq : (box36653_4_gram82_left.bind (run row36653Orientation.signs 1 0x2150)) = box36653_4_gram83_run0 := by decide +kernel

private theorem box36653_4_gram83_run : box36653_4_gram82_left.bind (run row36653Orientation.signs 1 0x2150) = box36653_4_gram83_run0 :=
  box36653_4_gram83_run0_eq

private def box36653_4_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram83_run0 0 0 0 8 (170735203596235) false).map Grid.toRows)
private def box36653_4_gram83_left : Option (Grid 11) := box36653_4_gram83_leftRows.map Grid.ofRows
private theorem box36653_4_gram83_left_eq : splitChild? row36653Orientation.signs box36653_4_gram83_run0 0 0 0 8 (170735203596235) false = box36653_4_gram83_left := by decide +kernel

private def box36653_4_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram83_run0 0 0 0 8 (170735203596235) true).map Grid.toRows)
private def box36653_4_gram83_right : Option (Grid 11) := box36653_4_gram83_rightRows.map Grid.ofRows
private theorem box36653_4_gram83_right_eq : splitChild? row36653Orientation.signs box36653_4_gram83_run0 0 0 0 8 (170735203596235) true = box36653_4_gram83_right := by decide +kernel

private def box36653_4_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram83_left.bind (run row36653Orientation.signs 8 0x853053a85083a34253804380536053104210321053a8a285408343803180))).map Grid.toRows)
private def box36653_4_gram84_run0 : Option (Grid 11) := box36653_4_gram84_run0Rows.map Grid.ofRows
private theorem box36653_4_gram84_run0_eq : (box36653_4_gram83_left.bind (run row36653Orientation.signs 8 0x853053a85083a34253804380536053104210321053a8a285408343803180)) = box36653_4_gram84_run0 := by decide +kernel

private def box36653_4_gram84_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram84_run0.bind (run row36653Orientation.signs 7 0x853053a85083a342538043805360))).map Grid.toRows)
private def box36653_4_gram84_run8 : Option (Grid 11) := box36653_4_gram84_run8Rows.map Grid.ofRows
private theorem box36653_4_gram84_run8_eq : (box36653_4_gram84_run0.bind (run row36653Orientation.signs 7 0x853053a85083a342538043805360)) = box36653_4_gram84_run8 := by decide +kernel

private theorem box36653_4_gram84_run : box36653_4_gram83_left.bind (run row36653Orientation.signs 15 0x853053a85083a34253804380536053104210321053a8a285408343803180) = box36653_4_gram84_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x853053a85083a34253804380536053104210321053a8a285408343803180 box36653_4_gram84_run0_eq (box36653_4_gram84_run8_eq)

def box36653_4_gram84 : Tree 11 := .close 15 0x853053a85083a34253804380536053104210321053a8a285408343803180
private theorem box36653_4_gram84_checked : box36653_4_gram84.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram83_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram84_run (by decide +kernel)

private def box36653_4_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram83_right.bind (run row36653Orientation.signs 8 0x53a8a34243805360531042103210a2856083408331808250))).map Grid.toRows)
private def box36653_4_gram85_run0 : Option (Grid 11) := box36653_4_gram85_run0Rows.map Grid.ofRows
private theorem box36653_4_gram85_run0_eq : (box36653_4_gram83_right.bind (run row36653Orientation.signs 8 0x53a8a34243805360531042103210a2856083408331808250)) = box36653_4_gram85_run0 := by decide +kernel

private def box36653_4_gram85_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram85_run0.bind (run row36653Orientation.signs 4 0x53a8a34243805360))).map Grid.toRows)
private def box36653_4_gram85_run8 : Option (Grid 11) := box36653_4_gram85_run8Rows.map Grid.ofRows
private theorem box36653_4_gram85_run8_eq : (box36653_4_gram85_run0.bind (run row36653Orientation.signs 4 0x53a8a34243805360)) = box36653_4_gram85_run8 := by decide +kernel

private theorem box36653_4_gram85_run : box36653_4_gram83_right.bind (run row36653Orientation.signs 12 0x53a8a34243805360531042103210a2856083408331808250) = box36653_4_gram85_run8 :=
  run_from_eq row36653Orientation.signs 8 4 0x53a8a34243805360531042103210a2856083408331808250 box36653_4_gram85_run0_eq (box36653_4_gram85_run8_eq)

def box36653_4_gram85 : Tree 11 := .close 12 0x53a8a34243805360531042103210a2856083408331808250
private theorem box36653_4_gram85_checked : box36653_4_gram85.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram83_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram85_run (by decide +kernel)

def box36653_4_gram83 : Tree 11 := .split 1 0x2150 0 8 (170735203596235) box36653_4_gram84 box36653_4_gram85
private theorem box36653_4_gram83_checked : box36653_4_gram83.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram82_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram83_run box36653_4_gram83_left_eq box36653_4_gram83_right_eq box36653_4_gram84_checked box36653_4_gram85_checked

private def box36653_4_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram82_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_4_gram86_run0 : Option (Grid 11) := box36653_4_gram86_run0Rows.map Grid.ofRows
private theorem box36653_4_gram86_run0_eq : (box36653_4_gram82_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_4_gram86_run0 := by decide +kernel

private theorem box36653_4_gram86_run : box36653_4_gram82_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_4_gram86_run0 :=
  box36653_4_gram86_run0_eq

private def box36653_4_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram86_run0 0 0 0 8 (170735203596235) false).map Grid.toRows)
private def box36653_4_gram86_left : Option (Grid 11) := box36653_4_gram86_leftRows.map Grid.ofRows
private theorem box36653_4_gram86_left_eq : splitChild? row36653Orientation.signs box36653_4_gram86_run0 0 0 0 8 (170735203596235) false = box36653_4_gram86_left := by decide +kernel

private def box36653_4_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram86_run0 0 0 0 8 (170735203596235) true).map Grid.toRows)
private def box36653_4_gram86_right : Option (Grid 11) := box36653_4_gram86_rightRows.map Grid.ofRows
private theorem box36653_4_gram86_right_eq : splitChild? row36653Orientation.signs box36653_4_gram86_run0 0 0 0 8 (170735203596235) true = box36653_4_gram86_right := by decide +kernel

private def box36653_4_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram86_left.bind (run row36653Orientation.signs 8 0xa38443804210408353104380318081508210))).map Grid.toRows)
private def box36653_4_gram87_run0 : Option (Grid 11) := box36653_4_gram87_run0Rows.map Grid.ofRows
private theorem box36653_4_gram87_run0_eq : (box36653_4_gram86_left.bind (run row36653Orientation.signs 8 0xa38443804210408353104380318081508210)) = box36653_4_gram87_run0 := by decide +kernel

private def box36653_4_gram87_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram87_run0.bind (run row36653Orientation.signs 1 0xa384))).map Grid.toRows)
private def box36653_4_gram87_run8 : Option (Grid 11) := box36653_4_gram87_run8Rows.map Grid.ofRows
private theorem box36653_4_gram87_run8_eq : (box36653_4_gram87_run0.bind (run row36653Orientation.signs 1 0xa384)) = box36653_4_gram87_run8 := by decide +kernel

private theorem box36653_4_gram87_run : box36653_4_gram86_left.bind (run row36653Orientation.signs 9 0xa38443804210408353104380318081508210) = box36653_4_gram87_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0xa38443804210408353104380318081508210 box36653_4_gram87_run0_eq (box36653_4_gram87_run8_eq)

private def box36653_4_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram87_run8 0 0 5 8 (-119471492268052) false).map Grid.toRows)
private def box36653_4_gram87_left : Option (Grid 11) := box36653_4_gram87_leftRows.map Grid.ofRows
private theorem box36653_4_gram87_left_eq : splitChild? row36653Orientation.signs box36653_4_gram87_run8 0 0 5 8 (-119471492268052) false = box36653_4_gram87_left := by decide +kernel

private def box36653_4_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram87_run8 0 0 5 8 (-119471492268052) true).map Grid.toRows)
private def box36653_4_gram87_right : Option (Grid 11) := box36653_4_gram87_rightRows.map Grid.ofRows
private theorem box36653_4_gram87_right_eq : splitChild? row36653Orientation.signs box36653_4_gram87_run8 0 0 5 8 (-119471492268052) true = box36653_4_gram87_right := by decide +kernel

private def box36653_4_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram87_left.bind (run row36653Orientation.signs 8 0x53603260605253a8a285658231808150))).map Grid.toRows)
private def box36653_4_gram88_run0 : Option (Grid 11) := box36653_4_gram88_run0Rows.map Grid.ofRows
private theorem box36653_4_gram88_run0_eq : (box36653_4_gram87_left.bind (run row36653Orientation.signs 8 0x53603260605253a8a285658231808150)) = box36653_4_gram88_run0 := by decide +kernel

private theorem box36653_4_gram88_run : box36653_4_gram87_left.bind (run row36653Orientation.signs 8 0x53603260605253a8a285658231808150) = box36653_4_gram88_run0 :=
  box36653_4_gram88_run0_eq

private def box36653_4_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram88_run0 0 0 0 5 (81023708771912) false).map Grid.toRows)
private def box36653_4_gram88_left : Option (Grid 11) := box36653_4_gram88_leftRows.map Grid.ofRows
private theorem box36653_4_gram88_left_eq : splitChild? row36653Orientation.signs box36653_4_gram88_run0 0 0 0 5 (81023708771912) false = box36653_4_gram88_left := by decide +kernel

private def box36653_4_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram88_run0 0 0 0 5 (81023708771912) true).map Grid.toRows)
private def box36653_4_gram88_right : Option (Grid 11) := box36653_4_gram88_rightRows.map Grid.ofRows
private theorem box36653_4_gram88_right_eq : splitChild? row36653Orientation.signs box36653_4_gram88_run0 0 0 0 5 (81023708771912) true = box36653_4_gram88_right := by decide +kernel

private def box36653_4_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram88_left.bind (run row36653Orientation.signs 8 0xa38553a4a354a342543142315380315021505410))).map Grid.toRows)
private def box36653_4_gram89_run0 : Option (Grid 11) := box36653_4_gram89_run0Rows.map Grid.ofRows
private theorem box36653_4_gram89_run0_eq : (box36653_4_gram88_left.bind (run row36653Orientation.signs 8 0xa38553a4a354a342543142315380315021505410)) = box36653_4_gram89_run0 := by decide +kernel

private def box36653_4_gram89_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram89_run0.bind (run row36653Orientation.signs 2 0xa38553a4))).map Grid.toRows)
private def box36653_4_gram89_run8 : Option (Grid 11) := box36653_4_gram89_run8Rows.map Grid.ofRows
private theorem box36653_4_gram89_run8_eq : (box36653_4_gram89_run0.bind (run row36653Orientation.signs 2 0xa38553a4)) = box36653_4_gram89_run8 := by decide +kernel

private theorem box36653_4_gram89_run : box36653_4_gram88_left.bind (run row36653Orientation.signs 10 0xa38553a4a354a342543142315380315021505410) = box36653_4_gram89_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0xa38553a4a354a342543142315380315021505410 box36653_4_gram89_run0_eq (box36653_4_gram89_run8_eq)

def box36653_4_gram89 : Tree 11 := .close 10 0xa38553a4a354a342543142315380315021505410
private theorem box36653_4_gram89_checked : box36653_4_gram89.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram88_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram89_run (by decide +kernel)

private def box36653_4_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram88_right.bind (run row36653Orientation.signs 8 0x53a8a3545431a3215380315021505410))).map Grid.toRows)
private def box36653_4_gram90_run0 : Option (Grid 11) := box36653_4_gram90_run0Rows.map Grid.ofRows
private theorem box36653_4_gram90_run0_eq : (box36653_4_gram88_right.bind (run row36653Orientation.signs 8 0x53a8a3545431a3215380315021505410)) = box36653_4_gram90_run0 := by decide +kernel

private theorem box36653_4_gram90_run : box36653_4_gram88_right.bind (run row36653Orientation.signs 8 0x53a8a3545431a3215380315021505410) = box36653_4_gram90_run0 :=
  box36653_4_gram90_run0_eq

def box36653_4_gram90 : Tree 11 := .close 8 0x53a8a3545431a3215380315021505410
private theorem box36653_4_gram90_checked : box36653_4_gram90.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram88_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram90_run (by decide +kernel)

def box36653_4_gram88 : Tree 11 := .split 8 0x53603260605253a8a285658231808150 0 5 (81023708771912) box36653_4_gram89 box36653_4_gram90
private theorem box36653_4_gram88_checked : box36653_4_gram88.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram87_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram88_run box36653_4_gram88_left_eq box36653_4_gram88_right_eq box36653_4_gram89_checked box36653_4_gram90_checked

private def box36653_4_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram87_right.bind (run row36653Orientation.signs 3 0x835053a85380))).map Grid.toRows)
private def box36653_4_gram91_run0 : Option (Grid 11) := box36653_4_gram91_run0Rows.map Grid.ofRows
private theorem box36653_4_gram91_run0_eq : (box36653_4_gram87_right.bind (run row36653Orientation.signs 3 0x835053a85380)) = box36653_4_gram91_run0 := by decide +kernel

private theorem box36653_4_gram91_run : box36653_4_gram87_right.bind (run row36653Orientation.signs 3 0x835053a85380) = box36653_4_gram91_run0 :=
  box36653_4_gram91_run0_eq

def box36653_4_gram91 : Tree 11 := .close 3 0x835053a85380
private theorem box36653_4_gram91_checked : box36653_4_gram91.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram87_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram91_run (by decide +kernel)

def box36653_4_gram87 : Tree 11 := .split 9 0xa38443804210408353104380318081508210 5 8 (-119471492268052) box36653_4_gram88 box36653_4_gram91
private theorem box36653_4_gram87_checked : box36653_4_gram87.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram86_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram87_run box36653_4_gram87_left_eq box36653_4_gram87_right_eq box36653_4_gram88_checked box36653_4_gram91_checked

private def box36653_4_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram86_right.bind (run row36653Orientation.signs 8 0x20535032536063503250653053a832a8a3424380536032605310821042104286a285608340834380318081308210))).map Grid.toRows)
private def box36653_4_gram92_run0 : Option (Grid 11) := box36653_4_gram92_run0Rows.map Grid.ofRows
private theorem box36653_4_gram92_run0_eq : (box36653_4_gram86_right.bind (run row36653Orientation.signs 8 0x20535032536063503250653053a832a8a3424380536032605310821042104286a285608340834380318081308210)) = box36653_4_gram92_run0 := by decide +kernel

private def box36653_4_gram92_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram92_run0.bind (run row36653Orientation.signs 8 0x20535032536063503250653053a832a8a342438053603260531082104210))).map Grid.toRows)
private def box36653_4_gram92_run8 : Option (Grid 11) := box36653_4_gram92_run8Rows.map Grid.ofRows
private theorem box36653_4_gram92_run8_eq : (box36653_4_gram92_run0.bind (run row36653Orientation.signs 8 0x20535032536063503250653053a832a8a342438053603260531082104210)) = box36653_4_gram92_run8 := by decide +kernel

private def box36653_4_gram92_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram92_run8.bind (run row36653Orientation.signs 7 0x20535032536063503250653053a8))).map Grid.toRows)
private def box36653_4_gram92_run16 : Option (Grid 11) := box36653_4_gram92_run16Rows.map Grid.ofRows
private theorem box36653_4_gram92_run16_eq : (box36653_4_gram92_run8.bind (run row36653Orientation.signs 7 0x20535032536063503250653053a8)) = box36653_4_gram92_run16 := by decide +kernel

private theorem box36653_4_gram92_run : box36653_4_gram86_right.bind (run row36653Orientation.signs 23 0x20535032536063503250653053a832a8a3424380536032605310821042104286a285608340834380318081308210) = box36653_4_gram92_run16 :=
  run_from_eq row36653Orientation.signs 8 15 0x20535032536063503250653053a832a8a3424380536032605310821042104286a285608340834380318081308210 box36653_4_gram92_run0_eq (run_from_eq row36653Orientation.signs 8 7 0x20535032536063503250653053a832a8a342438053603260531082104210 box36653_4_gram92_run8_eq (box36653_4_gram92_run16_eq))

def box36653_4_gram92 : Tree 11 := .close 23 0x20535032536063503250653053a832a8a3424380536032605310821042104286a285608340834380318081308210
private theorem box36653_4_gram92_checked : box36653_4_gram92.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram86_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram92_run (by decide +kernel)

def box36653_4_gram86 : Tree 11 := .split 1 0x2150 0 8 (170735203596235) box36653_4_gram87 box36653_4_gram92
private theorem box36653_4_gram86_checked : box36653_4_gram86.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram82_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram86_run box36653_4_gram86_left_eq box36653_4_gram86_right_eq box36653_4_gram87_checked box36653_4_gram92_checked

def box36653_4_gram82 : Tree 11 := .split 0 0x0 0 5 (68207780939866) box36653_4_gram83 box36653_4_gram86
private theorem box36653_4_gram82_checked : box36653_4_gram82.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram74_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram82_run box36653_4_gram82_left_eq box36653_4_gram82_right_eq box36653_4_gram83_checked box36653_4_gram86_checked

def box36653_4_gram74 : Tree 11 := .split 6 0x408343806083408381308210 5 8 (-145103347932144) box36653_4_gram75 box36653_4_gram82
private theorem box36653_4_gram74_checked : box36653_4_gram74.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram50_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram74_run box36653_4_gram74_left_eq box36653_4_gram74_right_eq box36653_4_gram75_checked box36653_4_gram82_checked

def box36653_4_gram50 : Tree 11 := .split 1 0x2150 0 8 (145103347932143) box36653_4_gram51 box36653_4_gram74
private theorem box36653_4_gram50_checked : box36653_4_gram50.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram42_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram50_run box36653_4_gram50_left_eq box36653_4_gram50_right_eq box36653_4_gram51_checked box36653_4_gram74_checked

def box36653_4_gram42 : Tree 11 := .split 0 0x0 0 5 (42575925275774) box36653_4_gram43 box36653_4_gram50
private theorem box36653_4_gram42_checked : box36653_4_gram42.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram41_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram42_run box36653_4_gram42_left_eq box36653_4_gram42_right_eq box36653_4_gram43_checked box36653_4_gram50_checked

private def box36653_4_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram41_right.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_4_gram93_run0 : Option (Grid 11) := box36653_4_gram93_run0Rows.map Grid.ofRows
private theorem box36653_4_gram93_run0_eq : (box36653_4_gram41_right.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_4_gram93_run0 := by decide +kernel

private theorem box36653_4_gram93_run : box36653_4_gram41_right.bind (run row36653Orientation.signs 1 0x53a8) = box36653_4_gram93_run0 :=
  box36653_4_gram93_run0_eq

private def box36653_4_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram93_run0 0 0 0 5 (42575925275774) false).map Grid.toRows)
private def box36653_4_gram93_left : Option (Grid 11) := box36653_4_gram93_leftRows.map Grid.ofRows
private theorem box36653_4_gram93_left_eq : splitChild? row36653Orientation.signs box36653_4_gram93_run0 0 0 0 5 (42575925275774) false = box36653_4_gram93_left := by decide +kernel

private def box36653_4_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram93_run0 0 0 0 5 (42575925275774) true).map Grid.toRows)
private def box36653_4_gram93_right : Option (Grid 11) := box36653_4_gram93_rightRows.map Grid.ofRows
private theorem box36653_4_gram93_right_eq : splitChild? row36653Orientation.signs box36653_4_gram93_run0 0 0 0 5 (42575925275774) true = box36653_4_gram93_right := by decide +kernel

private def box36653_4_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram93_left.bind (run row36653Orientation.signs 6 0x531021503120a05150212150))).map Grid.toRows)
private def box36653_4_gram94_run0 : Option (Grid 11) := box36653_4_gram94_run0Rows.map Grid.ofRows
private theorem box36653_4_gram94_run0_eq : (box36653_4_gram93_left.bind (run row36653Orientation.signs 6 0x531021503120a05150212150)) = box36653_4_gram94_run0 := by decide +kernel

private theorem box36653_4_gram94_run : box36653_4_gram93_left.bind (run row36653Orientation.signs 6 0x531021503120a05150212150) = box36653_4_gram94_run0 :=
  box36653_4_gram94_run0_eq

private def box36653_4_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram94_run0 0 0 0 8 (145103347932143) false).map Grid.toRows)
private def box36653_4_gram94_left : Option (Grid 11) := box36653_4_gram94_leftRows.map Grid.ofRows
private theorem box36653_4_gram94_left_eq : splitChild? row36653Orientation.signs box36653_4_gram94_run0 0 0 0 8 (145103347932143) false = box36653_4_gram94_left := by decide +kernel

private def box36653_4_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram94_run0 0 0 0 8 (145103347932143) true).map Grid.toRows)
private def box36653_4_gram94_right : Option (Grid 11) := box36653_4_gram94_rightRows.map Grid.ofRows
private theorem box36653_4_gram94_right_eq : splitChild? row36653Orientation.signs box36653_4_gram94_run0 0 0 0 8 (145103347932143) true = box36653_4_gram94_right := by decide +kernel

private def box36653_4_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram94_left.bind (run row36653Orientation.signs 8 0x40a5a0838053a042425140515480853053a8a38540515480853040515380))).map Grid.toRows)
private def box36653_4_gram95_run0 : Option (Grid 11) := box36653_4_gram95_run0Rows.map Grid.ofRows
private theorem box36653_4_gram95_run0_eq : (box36653_4_gram94_left.bind (run row36653Orientation.signs 8 0x40a5a0838053a042425140515480853053a8a38540515480853040515380)) = box36653_4_gram95_run0 := by decide +kernel

private def box36653_4_gram95_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram95_run0.bind (run row36653Orientation.signs 7 0x40a5a0838053a042425140515480))).map Grid.toRows)
private def box36653_4_gram95_run8 : Option (Grid 11) := box36653_4_gram95_run8Rows.map Grid.ofRows
private theorem box36653_4_gram95_run8_eq : (box36653_4_gram95_run0.bind (run row36653Orientation.signs 7 0x40a5a0838053a042425140515480)) = box36653_4_gram95_run8 := by decide +kernel

private theorem box36653_4_gram95_run : box36653_4_gram94_left.bind (run row36653Orientation.signs 15 0x40a5a0838053a042425140515480853053a8a38540515480853040515380) = box36653_4_gram95_run8 :=
  run_from_eq row36653Orientation.signs 8 7 0x40a5a0838053a042425140515480853053a8a38540515480853040515380 box36653_4_gram95_run0_eq (box36653_4_gram95_run8_eq)

def box36653_4_gram95 : Tree 11 := .close 15 0x40a5a0838053a042425140515480853053a8a38540515480853040515380
private theorem box36653_4_gram95_checked : box36653_4_gram95.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram94_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram95_run (by decide +kernel)

private def box36653_4_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram94_right.bind (run row36653Orientation.signs 1 0x5380))).map Grid.toRows)
private def box36653_4_gram96_run0 : Option (Grid 11) := box36653_4_gram96_run0Rows.map Grid.ofRows
private theorem box36653_4_gram96_run0_eq : (box36653_4_gram94_right.bind (run row36653Orientation.signs 1 0x5380)) = box36653_4_gram96_run0 := by decide +kernel

private theorem box36653_4_gram96_run : box36653_4_gram94_right.bind (run row36653Orientation.signs 1 0x5380) = box36653_4_gram96_run0 :=
  box36653_4_gram96_run0_eq

private def box36653_4_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram96_run0 0 0 5 8 (-42575925275775) false).map Grid.toRows)
private def box36653_4_gram96_left : Option (Grid 11) := box36653_4_gram96_leftRows.map Grid.ofRows
private theorem box36653_4_gram96_left_eq : splitChild? row36653Orientation.signs box36653_4_gram96_run0 0 0 5 8 (-42575925275775) false = box36653_4_gram96_left := by decide +kernel

private def box36653_4_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram96_run0 0 0 5 8 (-42575925275775) true).map Grid.toRows)
private def box36653_4_gram96_right : Option (Grid 11) := box36653_4_gram96_rightRows.map Grid.ofRows
private theorem box36653_4_gram96_right_eq : splitChild? row36653Orientation.signs box36653_4_gram96_run0 0 0 5 8 (-42575925275775) true = box36653_4_gram96_right := by decide +kernel

private def box36653_4_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram96_left.bind (run row36653Orientation.signs 4 0x53a8a38553808530))).map Grid.toRows)
private def box36653_4_gram97_run0 : Option (Grid 11) := box36653_4_gram97_run0Rows.map Grid.ofRows
private theorem box36653_4_gram97_run0_eq : (box36653_4_gram96_left.bind (run row36653Orientation.signs 4 0x53a8a38553808530)) = box36653_4_gram97_run0 := by decide +kernel

private theorem box36653_4_gram97_run : box36653_4_gram96_left.bind (run row36653Orientation.signs 4 0x53a8a38553808530) = box36653_4_gram97_run0 :=
  box36653_4_gram97_run0_eq

def box36653_4_gram97 : Tree 11 := .close 4 0x53a8a38553808530
private theorem box36653_4_gram97_checked : box36653_4_gram97.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram96_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram97_run (by decide +kernel)

private def box36653_4_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram96_right.bind (run row36653Orientation.signs 7 0x3120321032863184815282508530))).map Grid.toRows)
private def box36653_4_gram98_run0 : Option (Grid 11) := box36653_4_gram98_run0Rows.map Grid.ofRows
private theorem box36653_4_gram98_run0_eq : (box36653_4_gram96_right.bind (run row36653Orientation.signs 7 0x3120321032863184815282508530)) = box36653_4_gram98_run0 := by decide +kernel

private theorem box36653_4_gram98_run : box36653_4_gram96_right.bind (run row36653Orientation.signs 7 0x3120321032863184815282508530) = box36653_4_gram98_run0 :=
  box36653_4_gram98_run0_eq

def box36653_4_gram98 : Tree 11 := .close 7 0x3120321032863184815282508530
private theorem box36653_4_gram98_checked : box36653_4_gram98.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram96_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram98_run (by decide +kernel)

def box36653_4_gram96 : Tree 11 := .split 1 0x5380 5 8 (-42575925275775) box36653_4_gram97 box36653_4_gram98
private theorem box36653_4_gram96_checked : box36653_4_gram96.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram94_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram96_run box36653_4_gram96_left_eq box36653_4_gram96_right_eq box36653_4_gram97_checked box36653_4_gram98_checked

def box36653_4_gram94 : Tree 11 := .split 6 0x531021503120a05150212150 0 8 (145103347932143) box36653_4_gram95 box36653_4_gram96
private theorem box36653_4_gram94_checked : box36653_4_gram94.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram93_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram94_run box36653_4_gram94_left_eq box36653_4_gram94_right_eq box36653_4_gram95_checked box36653_4_gram96_checked

private def box36653_4_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram93_right.bind (run row36653Orientation.signs 1 0x2150))).map Grid.toRows)
private def box36653_4_gram99_run0 : Option (Grid 11) := box36653_4_gram99_run0Rows.map Grid.ofRows
private theorem box36653_4_gram99_run0_eq : (box36653_4_gram93_right.bind (run row36653Orientation.signs 1 0x2150)) = box36653_4_gram99_run0 := by decide +kernel

private theorem box36653_4_gram99_run : box36653_4_gram93_right.bind (run row36653Orientation.signs 1 0x2150) = box36653_4_gram99_run0 :=
  box36653_4_gram99_run0_eq

private def box36653_4_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram99_run0 0 0 0 8 (145103347932143) false).map Grid.toRows)
private def box36653_4_gram99_left : Option (Grid 11) := box36653_4_gram99_leftRows.map Grid.ofRows
private theorem box36653_4_gram99_left_eq : splitChild? row36653Orientation.signs box36653_4_gram99_run0 0 0 0 8 (145103347932143) false = box36653_4_gram99_left := by decide +kernel

private def box36653_4_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram99_run0 0 0 0 8 (145103347932143) true).map Grid.toRows)
private def box36653_4_gram99_right : Option (Grid 11) := box36653_4_gram99_rightRows.map Grid.ofRows
private theorem box36653_4_gram99_right_eq : splitChild? row36653Orientation.signs box36653_4_gram99_run0 0 0 0 8 (145103347932143) true = box36653_4_gram99_right := by decide +kernel

private theorem box36653_4_gram100_run : box36653_4_gram99_left.bind (run row36653Orientation.signs 0 0x0) = box36653_4_gram99_left :=
  run_from_zero row36653Orientation.signs 0 box36653_4_gram99_left

private def box36653_4_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram99_left 0 0 5 8 (-42575925275775) false).map Grid.toRows)
private def box36653_4_gram100_left : Option (Grid 11) := box36653_4_gram100_leftRows.map Grid.ofRows
private theorem box36653_4_gram100_left_eq : splitChild? row36653Orientation.signs box36653_4_gram99_left 0 0 5 8 (-42575925275775) false = box36653_4_gram100_left := by decide +kernel

private def box36653_4_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram99_left 0 0 5 8 (-42575925275775) true).map Grid.toRows)
private def box36653_4_gram100_right : Option (Grid 11) := box36653_4_gram100_rightRows.map Grid.ofRows
private theorem box36653_4_gram100_right_eq : splitChild? row36653Orientation.signs box36653_4_gram99_left 0 0 5 8 (-42575925275775) true = box36653_4_gram100_right := by decide +kernel

private def box36653_4_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram100_left.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_4_gram101_run0 : Option (Grid 11) := box36653_4_gram101_run0Rows.map Grid.ofRows
private theorem box36653_4_gram101_run0_eq : (box36653_4_gram100_left.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_4_gram101_run0 := by decide +kernel

private theorem box36653_4_gram101_run : box36653_4_gram100_left.bind (run row36653Orientation.signs 1 0x53a8) = box36653_4_gram101_run0 :=
  box36653_4_gram101_run0_eq

private def box36653_4_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram101_run0 0 0 0 5 (68207780939866) false).map Grid.toRows)
private def box36653_4_gram101_left : Option (Grid 11) := box36653_4_gram101_leftRows.map Grid.ofRows
private theorem box36653_4_gram101_left_eq : splitChild? row36653Orientation.signs box36653_4_gram101_run0 0 0 0 5 (68207780939866) false = box36653_4_gram101_left := by decide +kernel

private def box36653_4_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram101_run0 0 0 0 5 (68207780939866) true).map Grid.toRows)
private def box36653_4_gram101_right : Option (Grid 11) := box36653_4_gram101_rightRows.map Grid.ofRows
private theorem box36653_4_gram101_right_eq : splitChild? row36653Orientation.signs box36653_4_gram101_run0 0 0 0 5 (68207780939866) true = box36653_4_gram101_right := by decide +kernel

private def box36653_4_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram101_left.bind (run row36653Orientation.signs 8 0x85305320321053a850838053853053203120321053a8508331808150215085305320))).map Grid.toRows)
private def box36653_4_gram102_run0 : Option (Grid 11) := box36653_4_gram102_run0Rows.map Grid.ofRows
private theorem box36653_4_gram102_run0_eq : (box36653_4_gram101_left.bind (run row36653Orientation.signs 8 0x85305320321053a850838053853053203120321053a8508331808150215085305320)) = box36653_4_gram102_run0 := by decide +kernel

private def box36653_4_gram102_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram102_run0.bind (run row36653Orientation.signs 8 0x85305320321053a850838053853053203120))).map Grid.toRows)
private def box36653_4_gram102_run8 : Option (Grid 11) := box36653_4_gram102_run8Rows.map Grid.ofRows
private theorem box36653_4_gram102_run8_eq : (box36653_4_gram102_run0.bind (run row36653Orientation.signs 8 0x85305320321053a850838053853053203120)) = box36653_4_gram102_run8 := by decide +kernel

private def box36653_4_gram102_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram102_run8.bind (run row36653Orientation.signs 1 0x8530))).map Grid.toRows)
private def box36653_4_gram102_run16 : Option (Grid 11) := box36653_4_gram102_run16Rows.map Grid.ofRows
private theorem box36653_4_gram102_run16_eq : (box36653_4_gram102_run8.bind (run row36653Orientation.signs 1 0x8530)) = box36653_4_gram102_run16 := by decide +kernel

private theorem box36653_4_gram102_run : box36653_4_gram101_left.bind (run row36653Orientation.signs 17 0x85305320321053a850838053853053203120321053a8508331808150215085305320) = box36653_4_gram102_run16 :=
  run_from_eq row36653Orientation.signs 8 9 0x85305320321053a850838053853053203120321053a8508331808150215085305320 box36653_4_gram102_run0_eq (run_from_eq row36653Orientation.signs 8 1 0x85305320321053a850838053853053203120 box36653_4_gram102_run8_eq (box36653_4_gram102_run16_eq))

def box36653_4_gram102 : Tree 11 := .close 17 0x85305320321053a850838053853053203120321053a8508331808150215085305320
private theorem box36653_4_gram102_checked : box36653_4_gram102.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram101_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram102_run (by decide +kernel)

private def box36653_4_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram101_right.bind (run row36653Orientation.signs 3 0x821081502150))).map Grid.toRows)
private def box36653_4_gram103_run0 : Option (Grid 11) := box36653_4_gram103_run0Rows.map Grid.ofRows
private theorem box36653_4_gram103_run0_eq : (box36653_4_gram101_right.bind (run row36653Orientation.signs 3 0x821081502150)) = box36653_4_gram103_run0 := by decide +kernel

private theorem box36653_4_gram103_run : box36653_4_gram101_right.bind (run row36653Orientation.signs 3 0x821081502150) = box36653_4_gram103_run0 :=
  box36653_4_gram103_run0_eq

private def box36653_4_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram103_run0 0 0 0 8 (119471492268051) false).map Grid.toRows)
private def box36653_4_gram103_left : Option (Grid 11) := box36653_4_gram103_leftRows.map Grid.ofRows
private theorem box36653_4_gram103_left_eq : splitChild? row36653Orientation.signs box36653_4_gram103_run0 0 0 0 8 (119471492268051) false = box36653_4_gram103_left := by decide +kernel

private def box36653_4_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram103_run0 0 0 0 8 (119471492268051) true).map Grid.toRows)
private def box36653_4_gram103_right : Option (Grid 11) := box36653_4_gram103_rightRows.map Grid.ofRows
private theorem box36653_4_gram103_right_eq : splitChild? row36653Orientation.signs box36653_4_gram103_run0 0 0 0 8 (119471492268051) true = box36653_4_gram103_right := by decide +kernel

private def box36653_4_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram103_left.bind (run row36653Orientation.signs 8 0xa085a08350838053a052a3424251548053804380531032104286a2854081318082508150))).map Grid.toRows)
private def box36653_4_gram104_run0 : Option (Grid 11) := box36653_4_gram104_run0Rows.map Grid.ofRows
private theorem box36653_4_gram104_run0_eq : (box36653_4_gram103_left.bind (run row36653Orientation.signs 8 0xa085a08350838053a052a3424251548053804380531032104286a2854081318082508150)) = box36653_4_gram104_run0 := by decide +kernel

private def box36653_4_gram104_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram104_run0.bind (run row36653Orientation.signs 8 0xa085a08350838053a052a3424251548053804380))).map Grid.toRows)
private def box36653_4_gram104_run8 : Option (Grid 11) := box36653_4_gram104_run8Rows.map Grid.ofRows
private theorem box36653_4_gram104_run8_eq : (box36653_4_gram104_run0.bind (run row36653Orientation.signs 8 0xa085a08350838053a052a3424251548053804380)) = box36653_4_gram104_run8 := by decide +kernel

private def box36653_4_gram104_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram104_run8.bind (run row36653Orientation.signs 2 0xa085a083))).map Grid.toRows)
private def box36653_4_gram104_run16 : Option (Grid 11) := box36653_4_gram104_run16Rows.map Grid.ofRows
private theorem box36653_4_gram104_run16_eq : (box36653_4_gram104_run8.bind (run row36653Orientation.signs 2 0xa085a083)) = box36653_4_gram104_run16 := by decide +kernel

private theorem box36653_4_gram104_run : box36653_4_gram103_left.bind (run row36653Orientation.signs 18 0xa085a08350838053a052a3424251548053804380531032104286a2854081318082508150) = box36653_4_gram104_run16 :=
  run_from_eq row36653Orientation.signs 8 10 0xa085a08350838053a052a3424251548053804380531032104286a2854081318082508150 box36653_4_gram104_run0_eq (run_from_eq row36653Orientation.signs 8 2 0xa085a08350838053a052a3424251548053804380 box36653_4_gram104_run8_eq (box36653_4_gram104_run16_eq))

def box36653_4_gram104 : Tree 11 := .close 18 0xa085a08350838053a052a3424251548053804380531032104286a2854081318082508150
private theorem box36653_4_gram104_checked : box36653_4_gram104.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram103_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram104_run (by decide +kernel)

private def box36653_4_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram103_right.bind (run row36653Orientation.signs 4 0x8053538053103180))).map Grid.toRows)
private def box36653_4_gram105_run0 : Option (Grid 11) := box36653_4_gram105_run0Rows.map Grid.ofRows
private theorem box36653_4_gram105_run0_eq : (box36653_4_gram103_right.bind (run row36653Orientation.signs 4 0x8053538053103180)) = box36653_4_gram105_run0 := by decide +kernel

private theorem box36653_4_gram105_run : box36653_4_gram103_right.bind (run row36653Orientation.signs 4 0x8053538053103180) = box36653_4_gram105_run0 :=
  box36653_4_gram105_run0_eq

def box36653_4_gram105 : Tree 11 := .close 4 0x8053538053103180
private theorem box36653_4_gram105_checked : box36653_4_gram105.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram103_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram105_run (by decide +kernel)

def box36653_4_gram103 : Tree 11 := .split 3 0x821081502150 0 8 (119471492268051) box36653_4_gram104 box36653_4_gram105
private theorem box36653_4_gram103_checked : box36653_4_gram103.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram101_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram103_run box36653_4_gram103_left_eq box36653_4_gram103_right_eq box36653_4_gram104_checked box36653_4_gram105_checked

def box36653_4_gram101 : Tree 11 := .split 1 0x53a8 0 5 (68207780939866) box36653_4_gram102 box36653_4_gram103
private theorem box36653_4_gram101_checked : box36653_4_gram101.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram100_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram101_run box36653_4_gram101_left_eq box36653_4_gram101_right_eq box36653_4_gram102_checked box36653_4_gram103_checked

private def box36653_4_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram100_right.bind (run row36653Orientation.signs 1 0x5320))).map Grid.toRows)
private def box36653_4_gram106_run0 : Option (Grid 11) := box36653_4_gram106_run0Rows.map Grid.ofRows
private theorem box36653_4_gram106_run0_eq : (box36653_4_gram100_right.bind (run row36653Orientation.signs 1 0x5320)) = box36653_4_gram106_run0 := by decide +kernel

private theorem box36653_4_gram106_run : box36653_4_gram100_right.bind (run row36653Orientation.signs 1 0x5320) = box36653_4_gram106_run0 :=
  box36653_4_gram106_run0_eq

private def box36653_4_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram106_run0 0 0 5 8 (-16944069611683) false).map Grid.toRows)
private def box36653_4_gram106_left : Option (Grid 11) := box36653_4_gram106_leftRows.map Grid.ofRows
private theorem box36653_4_gram106_left_eq : splitChild? row36653Orientation.signs box36653_4_gram106_run0 0 0 5 8 (-16944069611683) false = box36653_4_gram106_left := by decide +kernel

private def box36653_4_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram106_run0 0 0 5 8 (-16944069611683) true).map Grid.toRows)
private def box36653_4_gram106_right : Option (Grid 11) := box36653_4_gram106_rightRows.map Grid.ofRows
private theorem box36653_4_gram106_right_eq : splitChild? row36653Orientation.signs box36653_4_gram106_run0 0 0 5 8 (-16944069611683) true = box36653_4_gram106_right := by decide +kernel

private def box36653_4_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram106_left.bind (run row36653Orientation.signs 2 0x805353a8))).map Grid.toRows)
private def box36653_4_gram107_run0 : Option (Grid 11) := box36653_4_gram107_run0Rows.map Grid.ofRows
private theorem box36653_4_gram107_run0_eq : (box36653_4_gram106_left.bind (run row36653Orientation.signs 2 0x805353a8)) = box36653_4_gram107_run0 := by decide +kernel

private theorem box36653_4_gram107_run : box36653_4_gram106_left.bind (run row36653Orientation.signs 2 0x805353a8) = box36653_4_gram107_run0 :=
  box36653_4_gram107_run0_eq

def box36653_4_gram107 : Tree 11 := .close 2 0x805353a8
private theorem box36653_4_gram107_checked : box36653_4_gram107.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram106_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram107_run (by decide +kernel)

private def box36653_4_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram106_right.bind (run row36653Orientation.signs 8 0xa051a150a08350838053a152a05253a8a385a2855380))).map Grid.toRows)
private def box36653_4_gram108_run0 : Option (Grid 11) := box36653_4_gram108_run0Rows.map Grid.ofRows
private theorem box36653_4_gram108_run0_eq : (box36653_4_gram106_right.bind (run row36653Orientation.signs 8 0xa051a150a08350838053a152a05253a8a385a2855380)) = box36653_4_gram108_run0 := by decide +kernel

private def box36653_4_gram108_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram108_run0.bind (run row36653Orientation.signs 3 0xa051a150a083))).map Grid.toRows)
private def box36653_4_gram108_run8 : Option (Grid 11) := box36653_4_gram108_run8Rows.map Grid.ofRows
private theorem box36653_4_gram108_run8_eq : (box36653_4_gram108_run0.bind (run row36653Orientation.signs 3 0xa051a150a083)) = box36653_4_gram108_run8 := by decide +kernel

private theorem box36653_4_gram108_run : box36653_4_gram106_right.bind (run row36653Orientation.signs 11 0xa051a150a08350838053a152a05253a8a385a2855380) = box36653_4_gram108_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0xa051a150a08350838053a152a05253a8a385a2855380 box36653_4_gram108_run0_eq (box36653_4_gram108_run8_eq)

def box36653_4_gram108 : Tree 11 := .close 11 0xa051a150a08350838053a152a05253a8a385a2855380
private theorem box36653_4_gram108_checked : box36653_4_gram108.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram106_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram108_run (by decide +kernel)

def box36653_4_gram106 : Tree 11 := .split 1 0x5320 5 8 (-16944069611683) box36653_4_gram107 box36653_4_gram108
private theorem box36653_4_gram106_checked : box36653_4_gram106.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram100_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram106_run box36653_4_gram106_left_eq box36653_4_gram106_right_eq box36653_4_gram107_checked box36653_4_gram108_checked

def box36653_4_gram100 : Tree 11 := .split 0 0x0 5 8 (-42575925275775) box36653_4_gram101 box36653_4_gram106
private theorem box36653_4_gram100_checked : box36653_4_gram100.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram99_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram100_run box36653_4_gram100_left_eq box36653_4_gram100_right_eq box36653_4_gram101_checked box36653_4_gram106_checked

private theorem box36653_4_gram109_run : box36653_4_gram99_right.bind (run row36653Orientation.signs 0 0x0) = box36653_4_gram99_right :=
  run_from_zero row36653Orientation.signs 0 box36653_4_gram99_right

private def box36653_4_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram99_right 0 0 5 8 (-42575925275775) false).map Grid.toRows)
private def box36653_4_gram109_left : Option (Grid 11) := box36653_4_gram109_leftRows.map Grid.ofRows
private theorem box36653_4_gram109_left_eq : splitChild? row36653Orientation.signs box36653_4_gram99_right 0 0 5 8 (-42575925275775) false = box36653_4_gram109_left := by decide +kernel

private def box36653_4_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram99_right 0 0 5 8 (-42575925275775) true).map Grid.toRows)
private def box36653_4_gram109_right : Option (Grid 11) := box36653_4_gram109_rightRows.map Grid.ofRows
private theorem box36653_4_gram109_right_eq : splitChild? row36653Orientation.signs box36653_4_gram99_right 0 0 5 8 (-42575925275775) true = box36653_4_gram109_right := by decide +kernel

private def box36653_4_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram109_left.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_4_gram110_run0 : Option (Grid 11) := box36653_4_gram110_run0Rows.map Grid.ofRows
private theorem box36653_4_gram110_run0_eq : (box36653_4_gram109_left.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_4_gram110_run0 := by decide +kernel

private theorem box36653_4_gram110_run : box36653_4_gram109_left.bind (run row36653Orientation.signs 1 0x53a8) = box36653_4_gram110_run0 :=
  box36653_4_gram110_run0_eq

private def box36653_4_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram110_run0 0 0 0 5 (68207780939866) false).map Grid.toRows)
private def box36653_4_gram110_left : Option (Grid 11) := box36653_4_gram110_leftRows.map Grid.ofRows
private theorem box36653_4_gram110_left_eq : splitChild? row36653Orientation.signs box36653_4_gram110_run0 0 0 0 5 (68207780939866) false = box36653_4_gram110_left := by decide +kernel

private def box36653_4_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram110_run0 0 0 0 5 (68207780939866) true).map Grid.toRows)
private def box36653_4_gram110_right : Option (Grid 11) := box36653_4_gram110_rightRows.map Grid.ofRows
private theorem box36653_4_gram110_right_eq : splitChild? row36653Orientation.signs box36653_4_gram110_run0 0 0 0 5 (68207780939866) true = box36653_4_gram110_right := by decide +kernel

private def box36653_4_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram110_left.bind (run row36653Orientation.signs 8 0x80535380536085305320321053a83285608380538250853053a880538530531053a831808530531053a88152318082508530531053a8815231808250853053a881528250853053103180815282502150))).map Grid.toRows)
private def box36653_4_gram111_run0 : Option (Grid 11) := box36653_4_gram111_run0Rows.map Grid.ofRows
private theorem box36653_4_gram111_run0_eq : (box36653_4_gram110_left.bind (run row36653Orientation.signs 8 0x80535380536085305320321053a83285608380538250853053a880538530531053a831808530531053a88152318082508530531053a8815231808250853053a881528250853053103180815282502150)) = box36653_4_gram111_run0 := by decide +kernel

private def box36653_4_gram111_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram111_run0.bind (run row36653Orientation.signs 8 0x80535380536085305320321053a83285608380538250853053a880538530531053a831808530531053a88152318082508530531053a8815231808250853053a8))).map Grid.toRows)
private def box36653_4_gram111_run8 : Option (Grid 11) := box36653_4_gram111_run8Rows.map Grid.ofRows
private theorem box36653_4_gram111_run8_eq : (box36653_4_gram111_run0.bind (run row36653Orientation.signs 8 0x80535380536085305320321053a83285608380538250853053a880538530531053a831808530531053a88152318082508530531053a8815231808250853053a8)) = box36653_4_gram111_run8 := by decide +kernel

private def box36653_4_gram111_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram111_run8.bind (run row36653Orientation.signs 8 0x80535380536085305320321053a83285608380538250853053a880538530531053a831808530531053a8815231808250))).map Grid.toRows)
private def box36653_4_gram111_run16 : Option (Grid 11) := box36653_4_gram111_run16Rows.map Grid.ofRows
private theorem box36653_4_gram111_run16_eq : (box36653_4_gram111_run8.bind (run row36653Orientation.signs 8 0x80535380536085305320321053a83285608380538250853053a880538530531053a831808530531053a8815231808250)) = box36653_4_gram111_run16 := by decide +kernel

private def box36653_4_gram111_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram111_run16.bind (run row36653Orientation.signs 8 0x80535380536085305320321053a83285608380538250853053a8805385305310))).map Grid.toRows)
private def box36653_4_gram111_run24 : Option (Grid 11) := box36653_4_gram111_run24Rows.map Grid.ofRows
private theorem box36653_4_gram111_run24_eq : (box36653_4_gram111_run16.bind (run row36653Orientation.signs 8 0x80535380536085305320321053a83285608380538250853053a8805385305310)) = box36653_4_gram111_run24 := by decide +kernel

private def box36653_4_gram111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram111_run24.bind (run row36653Orientation.signs 8 0x80535380536085305320321053a83285))).map Grid.toRows)
private def box36653_4_gram111_run32 : Option (Grid 11) := box36653_4_gram111_run32Rows.map Grid.ofRows
private theorem box36653_4_gram111_run32_eq : (box36653_4_gram111_run24.bind (run row36653Orientation.signs 8 0x80535380536085305320321053a83285)) = box36653_4_gram111_run32 := by decide +kernel

private theorem box36653_4_gram111_run : box36653_4_gram110_left.bind (run row36653Orientation.signs 40 0x80535380536085305320321053a83285608380538250853053a880538530531053a831808530531053a88152318082508530531053a8815231808250853053a881528250853053103180815282502150) = box36653_4_gram111_run32 :=
  run_from_eq row36653Orientation.signs 8 32 0x80535380536085305320321053a83285608380538250853053a880538530531053a831808530531053a88152318082508530531053a8815231808250853053a881528250853053103180815282502150 box36653_4_gram111_run0_eq (run_from_eq row36653Orientation.signs 8 24 0x80535380536085305320321053a83285608380538250853053a880538530531053a831808530531053a88152318082508530531053a8815231808250853053a8 box36653_4_gram111_run8_eq (run_from_eq row36653Orientation.signs 8 16 0x80535380536085305320321053a83285608380538250853053a880538530531053a831808530531053a8815231808250 box36653_4_gram111_run16_eq (run_from_eq row36653Orientation.signs 8 8 0x80535380536085305320321053a83285608380538250853053a8805385305310 box36653_4_gram111_run24_eq (box36653_4_gram111_run32_eq))))

def box36653_4_gram111 : Tree 11 := .close 40 0x80535380536085305320321053a83285608380538250853053a880538530531053a831808530531053a88152318082508530531053a8815231808250853053a881528250853053103180815282502150
private theorem box36653_4_gram111_checked : box36653_4_gram111.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram110_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram111_run (by decide +kernel)

private def box36653_4_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram110_right.bind (run row36653Orientation.signs 5 0x53103180815282102150))).map Grid.toRows)
private def box36653_4_gram112_run0 : Option (Grid 11) := box36653_4_gram112_run0Rows.map Grid.ofRows
private theorem box36653_4_gram112_run0_eq : (box36653_4_gram110_right.bind (run row36653Orientation.signs 5 0x53103180815282102150)) = box36653_4_gram112_run0 := by decide +kernel

private theorem box36653_4_gram112_run : box36653_4_gram110_right.bind (run row36653Orientation.signs 5 0x53103180815282102150) = box36653_4_gram112_run0 :=
  box36653_4_gram112_run0_eq

private def box36653_4_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram112_run0 0 0 0 8 (170735203596235) false).map Grid.toRows)
private def box36653_4_gram112_left : Option (Grid 11) := box36653_4_gram112_leftRows.map Grid.ofRows
private theorem box36653_4_gram112_left_eq : splitChild? row36653Orientation.signs box36653_4_gram112_run0 0 0 0 8 (170735203596235) false = box36653_4_gram112_left := by decide +kernel

private def box36653_4_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram112_run0 0 0 0 8 (170735203596235) true).map Grid.toRows)
private def box36653_4_gram112_right : Option (Grid 11) := box36653_4_gram112_rightRows.map Grid.ofRows
private theorem box36653_4_gram112_right_eq : splitChild? row36653Orientation.signs box36653_4_gram112_run0 0 0 0 8 (170735203596235) true = box36653_4_gram112_right := by decide +kernel

private def box36653_4_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram112_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380))).map Grid.toRows)
private def box36653_4_gram113_run0 : Option (Grid 11) := box36653_4_gram113_run0Rows.map Grid.ofRows
private theorem box36653_4_gram113_run0_eq : (box36653_4_gram112_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380)) = box36653_4_gram113_run0 := by decide +kernel

private theorem box36653_4_gram113_run : box36653_4_gram112_left.bind (run row36653Orientation.signs 4 0x853053a8a3855380) = box36653_4_gram113_run0 :=
  box36653_4_gram113_run0_eq

def box36653_4_gram113 : Tree 11 := .close 4 0x853053a8a3855380
private theorem box36653_4_gram113_checked : box36653_4_gram113.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram112_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram113_run (by decide +kernel)

private def box36653_4_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram112_right.bind (run row36653Orientation.signs 8 0x8350853053a8a342538043805360326042104286a285608340838210))).map Grid.toRows)
private def box36653_4_gram114_run0 : Option (Grid 11) := box36653_4_gram114_run0Rows.map Grid.ofRows
private theorem box36653_4_gram114_run0_eq : (box36653_4_gram112_right.bind (run row36653Orientation.signs 8 0x8350853053a8a342538043805360326042104286a285608340838210)) = box36653_4_gram114_run0 := by decide +kernel

private def box36653_4_gram114_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram114_run0.bind (run row36653Orientation.signs 6 0x8350853053a8a34253804380))).map Grid.toRows)
private def box36653_4_gram114_run8 : Option (Grid 11) := box36653_4_gram114_run8Rows.map Grid.ofRows
private theorem box36653_4_gram114_run8_eq : (box36653_4_gram114_run0.bind (run row36653Orientation.signs 6 0x8350853053a8a34253804380)) = box36653_4_gram114_run8 := by decide +kernel

private theorem box36653_4_gram114_run : box36653_4_gram112_right.bind (run row36653Orientation.signs 14 0x8350853053a8a342538043805360326042104286a285608340838210) = box36653_4_gram114_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x8350853053a8a342538043805360326042104286a285608340838210 box36653_4_gram114_run0_eq (box36653_4_gram114_run8_eq)

def box36653_4_gram114 : Tree 11 := .close 14 0x8350853053a8a342538043805360326042104286a285608340838210
private theorem box36653_4_gram114_checked : box36653_4_gram114.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram112_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram114_run (by decide +kernel)

def box36653_4_gram112 : Tree 11 := .split 5 0x53103180815282102150 0 8 (170735203596235) box36653_4_gram113 box36653_4_gram114
private theorem box36653_4_gram112_checked : box36653_4_gram112.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram110_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram112_run box36653_4_gram112_left_eq box36653_4_gram112_right_eq box36653_4_gram113_checked box36653_4_gram114_checked

def box36653_4_gram110 : Tree 11 := .split 1 0x53a8 0 5 (68207780939866) box36653_4_gram111 box36653_4_gram112
private theorem box36653_4_gram110_checked : box36653_4_gram110.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram109_left = true :=
  Tree.checkToFrom_split_eq box36653_4_gram110_run box36653_4_gram110_left_eq box36653_4_gram110_right_eq box36653_4_gram111_checked box36653_4_gram112_checked

private def box36653_4_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram109_right.bind (run row36653Orientation.signs 8 0x4083a052a385508353805310318053a8a28581528250))).map Grid.toRows)
private def box36653_4_gram115_run0 : Option (Grid 11) := box36653_4_gram115_run0Rows.map Grid.ofRows
private theorem box36653_4_gram115_run0_eq : (box36653_4_gram109_right.bind (run row36653Orientation.signs 8 0x4083a052a385508353805310318053a8a28581528250)) = box36653_4_gram115_run0 := by decide +kernel

private def box36653_4_gram115_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram115_run0.bind (run row36653Orientation.signs 3 0x4083a052a385))).map Grid.toRows)
private def box36653_4_gram115_run8 : Option (Grid 11) := box36653_4_gram115_run8Rows.map Grid.ofRows
private theorem box36653_4_gram115_run8_eq : (box36653_4_gram115_run0.bind (run row36653Orientation.signs 3 0x4083a052a385)) = box36653_4_gram115_run8 := by decide +kernel

private theorem box36653_4_gram115_run : box36653_4_gram109_right.bind (run row36653Orientation.signs 11 0x4083a052a385508353805310318053a8a28581528250) = box36653_4_gram115_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x4083a052a385508353805310318053a8a28581528250 box36653_4_gram115_run0_eq (box36653_4_gram115_run8_eq)

private def box36653_4_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram115_run8 0 0 0 8 (170735203596235) false).map Grid.toRows)
private def box36653_4_gram115_left : Option (Grid 11) := box36653_4_gram115_leftRows.map Grid.ofRows
private theorem box36653_4_gram115_left_eq : splitChild? row36653Orientation.signs box36653_4_gram115_run8 0 0 0 8 (170735203596235) false = box36653_4_gram115_left := by decide +kernel

private def box36653_4_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_4_gram115_run8 0 0 0 8 (170735203596235) true).map Grid.toRows)
private def box36653_4_gram115_right : Option (Grid 11) := box36653_4_gram115_rightRows.map Grid.ofRows
private theorem box36653_4_gram115_right_eq : splitChild? row36653Orientation.signs box36653_4_gram115_run8 0 0 0 8 (170735203596235) true = box36653_4_gram115_right := by decide +kernel

private def box36653_4_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram115_left.bind (run row36653Orientation.signs 8 0xa4505410a054a0835083408380534051548053804380))).map Grid.toRows)
private def box36653_4_gram116_run0 : Option (Grid 11) := box36653_4_gram116_run0Rows.map Grid.ofRows
private theorem box36653_4_gram116_run0_eq : (box36653_4_gram115_left.bind (run row36653Orientation.signs 8 0xa4505410a054a0835083408380534051548053804380)) = box36653_4_gram116_run0 := by decide +kernel

private def box36653_4_gram116_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram116_run0.bind (run row36653Orientation.signs 3 0xa4505410a054))).map Grid.toRows)
private def box36653_4_gram116_run8 : Option (Grid 11) := box36653_4_gram116_run8Rows.map Grid.ofRows
private theorem box36653_4_gram116_run8_eq : (box36653_4_gram116_run0.bind (run row36653Orientation.signs 3 0xa4505410a054)) = box36653_4_gram116_run8 := by decide +kernel

private theorem box36653_4_gram116_run : box36653_4_gram115_left.bind (run row36653Orientation.signs 11 0xa4505410a054a0835083408380534051548053804380) = box36653_4_gram116_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0xa4505410a054a0835083408380534051548053804380 box36653_4_gram116_run0_eq (box36653_4_gram116_run8_eq)

def box36653_4_gram116 : Tree 11 := .close 11 0xa4505410a054a0835083408380534051548053804380
private theorem box36653_4_gram116_checked : box36653_4_gram116.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram115_left = true :=
  Tree.checkToFrom_close_eq box36653_4_gram116_run (by decide +kernel)

private def box36653_4_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram115_right.bind (run row36653Orientation.signs 8 0x504154a0a054a08340834051548043805410a3855083408353804380))).map Grid.toRows)
private def box36653_4_gram117_run0 : Option (Grid 11) := box36653_4_gram117_run0Rows.map Grid.ofRows
private theorem box36653_4_gram117_run0_eq : (box36653_4_gram115_right.bind (run row36653Orientation.signs 8 0x504154a0a054a08340834051548043805410a3855083408353804380)) = box36653_4_gram117_run0 := by decide +kernel

private def box36653_4_gram117_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_4_gram117_run0.bind (run row36653Orientation.signs 6 0x504154a0a054a08340834051))).map Grid.toRows)
private def box36653_4_gram117_run8 : Option (Grid 11) := box36653_4_gram117_run8Rows.map Grid.ofRows
private theorem box36653_4_gram117_run8_eq : (box36653_4_gram117_run0.bind (run row36653Orientation.signs 6 0x504154a0a054a08340834051)) = box36653_4_gram117_run8 := by decide +kernel

private theorem box36653_4_gram117_run : box36653_4_gram115_right.bind (run row36653Orientation.signs 14 0x504154a0a054a08340834051548043805410a3855083408353804380) = box36653_4_gram117_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x504154a0a054a08340834051548043805410a3855083408353804380 box36653_4_gram117_run0_eq (box36653_4_gram117_run8_eq)

def box36653_4_gram117 : Tree 11 := .close 14 0x504154a0a054a08340834051548043805410a3855083408353804380
private theorem box36653_4_gram117_checked : box36653_4_gram117.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram115_right = true :=
  Tree.checkToFrom_close_eq box36653_4_gram117_run (by decide +kernel)

def box36653_4_gram115 : Tree 11 := .split 11 0x4083a052a385508353805310318053a8a28581528250 0 8 (170735203596235) box36653_4_gram116 box36653_4_gram117
private theorem box36653_4_gram115_checked : box36653_4_gram115.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram109_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram115_run box36653_4_gram115_left_eq box36653_4_gram115_right_eq box36653_4_gram116_checked box36653_4_gram117_checked

def box36653_4_gram109 : Tree 11 := .split 0 0x0 5 8 (-42575925275775) box36653_4_gram110 box36653_4_gram115
private theorem box36653_4_gram109_checked : box36653_4_gram109.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram99_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram109_run box36653_4_gram109_left_eq box36653_4_gram109_right_eq box36653_4_gram110_checked box36653_4_gram115_checked

def box36653_4_gram99 : Tree 11 := .split 1 0x2150 0 8 (145103347932143) box36653_4_gram100 box36653_4_gram109
private theorem box36653_4_gram99_checked : box36653_4_gram99.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram93_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram99_run box36653_4_gram99_left_eq box36653_4_gram99_right_eq box36653_4_gram100_checked box36653_4_gram109_checked

def box36653_4_gram93 : Tree 11 := .split 1 0x53a8 0 5 (42575925275774) box36653_4_gram94 box36653_4_gram99
private theorem box36653_4_gram93_checked : box36653_4_gram93.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram41_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram93_run box36653_4_gram93_left_eq box36653_4_gram93_right_eq box36653_4_gram94_checked box36653_4_gram99_checked

def box36653_4_gram41 : Tree 11 := .split 0 0x0 5 8 (-93839636603959) box36653_4_gram42 box36653_4_gram93
theorem box36653_4_gram41_checked : box36653_4_gram41.checkToFrom row36653Orientation.signs (fun _ => false) box36653_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box36653_4_gram41_run box36653_4_gram41_left_eq box36653_4_gram41_right_eq box36653_4_gram42_checked box36653_4_gram93_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
