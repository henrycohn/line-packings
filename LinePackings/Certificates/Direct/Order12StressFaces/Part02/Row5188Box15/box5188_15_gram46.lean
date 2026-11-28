module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box15.Bounds

/-! # Gram checks for row 5188 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5188_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram0_right.bind (run row5188Orientation.signs 8 0x213042103210326121303210326121303210326121303210326121303210326121303210326121303210))).map Grid.toRows)
private def box5188_15_gram46_run0 : Option (Grid 12) := box5188_15_gram46_run0Rows.map Grid.ofRows
private theorem box5188_15_gram46_run0_eq : (box5188_15_gram0_right.bind (run row5188Orientation.signs 8 0x213042103210326121303210326121303210326121303210326121303210326121303210326121303210)) = box5188_15_gram46_run0 := by decide +kernel

private def box5188_15_gram46_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram46_run0.bind (run row5188Orientation.signs 8 0x2130421032103261213032103261213032103261213032103261))).map Grid.toRows)
private def box5188_15_gram46_run8 : Option (Grid 12) := box5188_15_gram46_run8Rows.map Grid.ofRows
private theorem box5188_15_gram46_run8_eq : (box5188_15_gram46_run0.bind (run row5188Orientation.signs 8 0x2130421032103261213032103261213032103261213032103261)) = box5188_15_gram46_run8 := by decide +kernel

private def box5188_15_gram46_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram46_run8.bind (run row5188Orientation.signs 5 0x21304210321032612130))).map Grid.toRows)
private def box5188_15_gram46_run16 : Option (Grid 12) := box5188_15_gram46_run16Rows.map Grid.ofRows
private theorem box5188_15_gram46_run16_eq : (box5188_15_gram46_run8.bind (run row5188Orientation.signs 5 0x21304210321032612130)) = box5188_15_gram46_run16 := by decide +kernel

private theorem box5188_15_gram46_run : box5188_15_gram0_right.bind (run row5188Orientation.signs 21 0x213042103210326121303210326121303210326121303210326121303210326121303210326121303210) = box5188_15_gram46_run16 :=
  run_from_eq row5188Orientation.signs 8 13 0x213042103210326121303210326121303210326121303210326121303210326121303210326121303210 box5188_15_gram46_run0_eq (run_from_eq row5188Orientation.signs 8 5 0x2130421032103261213032103261213032103261213032103261 box5188_15_gram46_run8_eq (box5188_15_gram46_run16_eq))

private def box5188_15_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_15_gram46_run16 0 0 3 9 (-100096392882303) false).map Grid.toRows)
private def box5188_15_gram46_left : Option (Grid 12) := box5188_15_gram46_leftRows.map Grid.ofRows
private theorem box5188_15_gram46_left_eq : splitChild? row5188Orientation.signs box5188_15_gram46_run16 0 0 3 9 (-100096392882303) false = box5188_15_gram46_left := by decide +kernel

private def box5188_15_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_15_gram46_run16 0 0 3 9 (-100096392882303) true).map Grid.toRows)
private def box5188_15_gram46_right : Option (Grid 12) := box5188_15_gram46_rightRows.map Grid.ofRows
private theorem box5188_15_gram46_right_eq : splitChild? row5188Orientation.signs box5188_15_gram46_run16 0 0 3 9 (-100096392882303) true = box5188_15_gram46_right := by decide +kernel

private theorem box5188_15_gram47_run : box5188_15_gram46_left.bind (run row5188Orientation.signs 0 0x0) = box5188_15_gram46_left :=
  run_from_zero row5188Orientation.signs 0 box5188_15_gram46_left

private def box5188_15_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_15_gram46_left 0 0 2 9 (158078026403057) false).map Grid.toRows)
private def box5188_15_gram47_left : Option (Grid 12) := box5188_15_gram47_leftRows.map Grid.ofRows
private theorem box5188_15_gram47_left_eq : splitChild? row5188Orientation.signs box5188_15_gram46_left 0 0 2 9 (158078026403057) false = box5188_15_gram47_left := by decide +kernel

private def box5188_15_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_15_gram46_left 0 0 2 9 (158078026403057) true).map Grid.toRows)
private def box5188_15_gram47_right : Option (Grid 12) := box5188_15_gram47_rightRows.map Grid.ofRows
private theorem box5188_15_gram47_right_eq : splitChild? row5188Orientation.signs box5188_15_gram46_left 0 0 2 9 (158078026403057) true = box5188_15_gram47_right := by decide +kernel

private def box5188_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram47_left.bind (run row5188Orientation.signs 1 0x4293))).map Grid.toRows)
private def box5188_15_gram48_run0 : Option (Grid 12) := box5188_15_gram48_run0Rows.map Grid.ofRows
private theorem box5188_15_gram48_run0_eq : (box5188_15_gram47_left.bind (run row5188Orientation.signs 1 0x4293)) = box5188_15_gram48_run0 := by decide +kernel

private theorem box5188_15_gram48_run : box5188_15_gram47_left.bind (run row5188Orientation.signs 1 0x4293) = box5188_15_gram48_run0 :=
  box5188_15_gram48_run0_eq

private def box5188_15_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_15_gram48_run0 0 0 2 3 (88266528995791) false).map Grid.toRows)
private def box5188_15_gram48_left : Option (Grid 12) := box5188_15_gram48_leftRows.map Grid.ofRows
private theorem box5188_15_gram48_left_eq : splitChild? row5188Orientation.signs box5188_15_gram48_run0 0 0 2 3 (88266528995791) false = box5188_15_gram48_left := by decide +kernel

private def box5188_15_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_15_gram48_run0 0 0 2 3 (88266528995791) true).map Grid.toRows)
private def box5188_15_gram48_right : Option (Grid 12) := box5188_15_gram48_rightRows.map Grid.ofRows
private theorem box5188_15_gram48_right_eq : splitChild? row5188Orientation.signs box5188_15_gram48_run0 0 0 2 3 (88266528995791) true = box5188_15_gram48_right := by decide +kernel

private def box5188_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram48_left.bind (run row5188Orientation.signs 8 0x429554323241432142304210539742933261403193214321613042102163603240314321))).map Grid.toRows)
private def box5188_15_gram49_run0 : Option (Grid 12) := box5188_15_gram49_run0Rows.map Grid.ofRows
private theorem box5188_15_gram49_run0_eq : (box5188_15_gram48_left.bind (run row5188Orientation.signs 8 0x429554323241432142304210539742933261403193214321613042102163603240314321)) = box5188_15_gram49_run0 := by decide +kernel

private def box5188_15_gram49_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram49_run0.bind (run row5188Orientation.signs 8 0x4295543232414321423042105397429332614031))).map Grid.toRows)
private def box5188_15_gram49_run8 : Option (Grid 12) := box5188_15_gram49_run8Rows.map Grid.ofRows
private theorem box5188_15_gram49_run8_eq : (box5188_15_gram49_run0.bind (run row5188Orientation.signs 8 0x4295543232414321423042105397429332614031)) = box5188_15_gram49_run8 := by decide +kernel

private def box5188_15_gram49_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram49_run8.bind (run row5188Orientation.signs 2 0x42955432))).map Grid.toRows)
private def box5188_15_gram49_run16 : Option (Grid 12) := box5188_15_gram49_run16Rows.map Grid.ofRows
private theorem box5188_15_gram49_run16_eq : (box5188_15_gram49_run8.bind (run row5188Orientation.signs 2 0x42955432)) = box5188_15_gram49_run16 := by decide +kernel

private theorem box5188_15_gram49_run : box5188_15_gram48_left.bind (run row5188Orientation.signs 18 0x429554323241432142304210539742933261403193214321613042102163603240314321) = box5188_15_gram49_run16 :=
  run_from_eq row5188Orientation.signs 8 10 0x429554323241432142304210539742933261403193214321613042102163603240314321 box5188_15_gram49_run0_eq (run_from_eq row5188Orientation.signs 8 2 0x4295543232414321423042105397429332614031 box5188_15_gram49_run8_eq (box5188_15_gram49_run16_eq))

def box5188_15_gram49 : Tree 12 := .close 18 0x429554323241432142304210539742933261403193214321613042102163603240314321
private theorem box5188_15_gram49_checked : box5188_15_gram49.checkToFrom row5188Orientation.signs (fun _ => false) box5188_15_gram48_left = true :=
  Tree.checkToFrom_close_eq box5188_15_gram49_run (by decide +kernel)

private def box5188_15_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram48_right.bind (run row5188Orientation.signs 2 0x32412130))).map Grid.toRows)
private def box5188_15_gram50_run0 : Option (Grid 12) := box5188_15_gram50_run0Rows.map Grid.ofRows
private theorem box5188_15_gram50_run0_eq : (box5188_15_gram48_right.bind (run row5188Orientation.signs 2 0x32412130)) = box5188_15_gram50_run0 := by decide +kernel

private theorem box5188_15_gram50_run : box5188_15_gram48_right.bind (run row5188Orientation.signs 2 0x32412130) = box5188_15_gram50_run0 :=
  box5188_15_gram50_run0_eq

def box5188_15_gram50 : Tree 12 := .close 2 0x32412130
private theorem box5188_15_gram50_checked : box5188_15_gram50.checkToFrom row5188Orientation.signs (fun _ => false) box5188_15_gram48_right = true :=
  Tree.checkToFrom_close_eq box5188_15_gram50_run (by decide +kernel)

def box5188_15_gram48 : Tree 12 := .split 1 0x4293 2 3 (88266528995791) box5188_15_gram49 box5188_15_gram50
private theorem box5188_15_gram48_checked : box5188_15_gram48.checkToFrom row5188Orientation.signs (fun _ => false) box5188_15_gram47_left = true :=
  Tree.checkToFrom_split_eq box5188_15_gram48_run box5188_15_gram48_left_eq box5188_15_gram48_right_eq box5188_15_gram49_checked box5188_15_gram50_checked

private def box5188_15_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram47_right.bind (run row5188Orientation.signs 3 0x603232414293))).map Grid.toRows)
private def box5188_15_gram51_run0 : Option (Grid 12) := box5188_15_gram51_run0Rows.map Grid.ofRows
private theorem box5188_15_gram51_run0_eq : (box5188_15_gram47_right.bind (run row5188Orientation.signs 3 0x603232414293)) = box5188_15_gram51_run0 := by decide +kernel

private theorem box5188_15_gram51_run : box5188_15_gram47_right.bind (run row5188Orientation.signs 3 0x603232414293) = box5188_15_gram51_run0 :=
  box5188_15_gram51_run0_eq

def box5188_15_gram51 : Tree 12 := .close 3 0x603232414293
private theorem box5188_15_gram51_checked : box5188_15_gram51.checkToFrom row5188Orientation.signs (fun _ => false) box5188_15_gram47_right = true :=
  Tree.checkToFrom_close_eq box5188_15_gram51_run (by decide +kernel)

def box5188_15_gram47 : Tree 12 := .split 0 0x0 2 9 (158078026403057) box5188_15_gram48 box5188_15_gram51
private theorem box5188_15_gram47_checked : box5188_15_gram47.checkToFrom row5188Orientation.signs (fun _ => false) box5188_15_gram46_left = true :=
  Tree.checkToFrom_split_eq box5188_15_gram47_run box5188_15_gram47_left_eq box5188_15_gram47_right_eq box5188_15_gram48_checked box5188_15_gram51_checked

private theorem box5188_15_gram52_run : box5188_15_gram46_right.bind (run row5188Orientation.signs 0 0x0) = box5188_15_gram46_right :=
  run_from_zero row5188Orientation.signs 0 box5188_15_gram46_right

private def box5188_15_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_15_gram46_right 0 0 2 9 (158078026403057) false).map Grid.toRows)
private def box5188_15_gram52_left : Option (Grid 12) := box5188_15_gram52_leftRows.map Grid.ofRows
private theorem box5188_15_gram52_left_eq : splitChild? row5188Orientation.signs box5188_15_gram46_right 0 0 2 9 (158078026403057) false = box5188_15_gram52_left := by decide +kernel

private def box5188_15_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_15_gram46_right 0 0 2 9 (158078026403057) true).map Grid.toRows)
private def box5188_15_gram52_right : Option (Grid 12) := box5188_15_gram52_rightRows.map Grid.ofRows
private theorem box5188_15_gram52_right_eq : splitChild? row5188Orientation.signs box5188_15_gram46_right 0 0 2 9 (158078026403057) true = box5188_15_gram52_right := by decide +kernel

private def box5188_15_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram52_left.bind (run row5188Orientation.signs 2 0x72954295))).map Grid.toRows)
private def box5188_15_gram53_run0 : Option (Grid 12) := box5188_15_gram53_run0Rows.map Grid.ofRows
private theorem box5188_15_gram53_run0_eq : (box5188_15_gram52_left.bind (run row5188Orientation.signs 2 0x72954295)) = box5188_15_gram53_run0 := by decide +kernel

private theorem box5188_15_gram53_run : box5188_15_gram52_left.bind (run row5188Orientation.signs 2 0x72954295) = box5188_15_gram53_run0 :=
  box5188_15_gram53_run0_eq

private def box5188_15_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_15_gram53_run0 0 0 2 3 (88202709844687) false).map Grid.toRows)
private def box5188_15_gram53_left : Option (Grid 12) := box5188_15_gram53_leftRows.map Grid.ofRows
private theorem box5188_15_gram53_left_eq : splitChild? row5188Orientation.signs box5188_15_gram53_run0 0 0 2 3 (88202709844687) false = box5188_15_gram53_left := by decide +kernel

private def box5188_15_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_15_gram53_run0 0 0 2 3 (88202709844687) true).map Grid.toRows)
private def box5188_15_gram53_right : Option (Grid 12) := box5188_15_gram53_rightRows.map Grid.ofRows
private theorem box5188_15_gram53_right_eq : splitChild? row5188Orientation.signs box5188_15_gram53_run0 0 0 2 3 (88202709844687) true = box5188_15_gram53_right := by decide +kernel

private def box5188_15_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram53_left.bind (run row5188Orientation.signs 8 0x74324321427072957542403143217540423072435492326140314321427072406130421021635062603240314321402172302130))).map Grid.toRows)
private def box5188_15_gram54_run0 : Option (Grid 12) := box5188_15_gram54_run0Rows.map Grid.ofRows
private theorem box5188_15_gram54_run0_eq : (box5188_15_gram53_left.bind (run row5188Orientation.signs 8 0x74324321427072957542403143217540423072435492326140314321427072406130421021635062603240314321402172302130)) = box5188_15_gram54_run0 := by decide +kernel

private def box5188_15_gram54_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram54_run0.bind (run row5188Orientation.signs 8 0x743243214270729575424031432175404230724354923261403143214270724061304210))).map Grid.toRows)
private def box5188_15_gram54_run8 : Option (Grid 12) := box5188_15_gram54_run8Rows.map Grid.ofRows
private theorem box5188_15_gram54_run8_eq : (box5188_15_gram54_run0.bind (run row5188Orientation.signs 8 0x743243214270729575424031432175404230724354923261403143214270724061304210)) = box5188_15_gram54_run8 := by decide +kernel

private def box5188_15_gram54_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram54_run8.bind (run row5188Orientation.signs 8 0x7432432142707295754240314321754042307243))).map Grid.toRows)
private def box5188_15_gram54_run16 : Option (Grid 12) := box5188_15_gram54_run16Rows.map Grid.ofRows
private theorem box5188_15_gram54_run16_eq : (box5188_15_gram54_run8.bind (run row5188Orientation.signs 8 0x7432432142707295754240314321754042307243)) = box5188_15_gram54_run16 := by decide +kernel

private def box5188_15_gram54_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram54_run16.bind (run row5188Orientation.signs 2 0x74324321))).map Grid.toRows)
private def box5188_15_gram54_run24 : Option (Grid 12) := box5188_15_gram54_run24Rows.map Grid.ofRows
private theorem box5188_15_gram54_run24_eq : (box5188_15_gram54_run16.bind (run row5188Orientation.signs 2 0x74324321)) = box5188_15_gram54_run24 := by decide +kernel

private theorem box5188_15_gram54_run : box5188_15_gram53_left.bind (run row5188Orientation.signs 26 0x74324321427072957542403143217540423072435492326140314321427072406130421021635062603240314321402172302130) = box5188_15_gram54_run24 :=
  run_from_eq row5188Orientation.signs 8 18 0x74324321427072957542403143217540423072435492326140314321427072406130421021635062603240314321402172302130 box5188_15_gram54_run0_eq (run_from_eq row5188Orientation.signs 8 10 0x743243214270729575424031432175404230724354923261403143214270724061304210 box5188_15_gram54_run8_eq (run_from_eq row5188Orientation.signs 8 2 0x7432432142707295754240314321754042307243 box5188_15_gram54_run16_eq (box5188_15_gram54_run24_eq)))

def box5188_15_gram54 : Tree 12 := .close 26 0x74324321427072957542403143217540423072435492326140314321427072406130421021635062603240314321402172302130
private theorem box5188_15_gram54_checked : box5188_15_gram54.checkToFrom row5188Orientation.signs (fun _ => false) box5188_15_gram53_left = true :=
  Tree.checkToFrom_close_eq box5188_15_gram54_run (by decide +kernel)

private def box5188_15_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram53_right.bind (run row5188Orientation.signs 2 0x32412130))).map Grid.toRows)
private def box5188_15_gram55_run0 : Option (Grid 12) := box5188_15_gram55_run0Rows.map Grid.ofRows
private theorem box5188_15_gram55_run0_eq : (box5188_15_gram53_right.bind (run row5188Orientation.signs 2 0x32412130)) = box5188_15_gram55_run0 := by decide +kernel

private theorem box5188_15_gram55_run : box5188_15_gram53_right.bind (run row5188Orientation.signs 2 0x32412130) = box5188_15_gram55_run0 :=
  box5188_15_gram55_run0_eq

def box5188_15_gram55 : Tree 12 := .close 2 0x32412130
private theorem box5188_15_gram55_checked : box5188_15_gram55.checkToFrom row5188Orientation.signs (fun _ => false) box5188_15_gram53_right = true :=
  Tree.checkToFrom_close_eq box5188_15_gram55_run (by decide +kernel)

def box5188_15_gram53 : Tree 12 := .split 2 0x72954295 2 3 (88202709844687) box5188_15_gram54 box5188_15_gram55
private theorem box5188_15_gram53_checked : box5188_15_gram53.checkToFrom row5188Orientation.signs (fun _ => false) box5188_15_gram52_left = true :=
  Tree.checkToFrom_split_eq box5188_15_gram53_run box5188_15_gram53_left_eq box5188_15_gram53_right_eq box5188_15_gram54_checked box5188_15_gram55_checked

private def box5188_15_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_15_gram52_right.bind (run row5188Orientation.signs 3 0x216332414295))).map Grid.toRows)
private def box5188_15_gram56_run0 : Option (Grid 12) := box5188_15_gram56_run0Rows.map Grid.ofRows
private theorem box5188_15_gram56_run0_eq : (box5188_15_gram52_right.bind (run row5188Orientation.signs 3 0x216332414295)) = box5188_15_gram56_run0 := by decide +kernel

private theorem box5188_15_gram56_run : box5188_15_gram52_right.bind (run row5188Orientation.signs 3 0x216332414295) = box5188_15_gram56_run0 :=
  box5188_15_gram56_run0_eq

def box5188_15_gram56 : Tree 12 := .close 3 0x216332414295
private theorem box5188_15_gram56_checked : box5188_15_gram56.checkToFrom row5188Orientation.signs (fun _ => false) box5188_15_gram52_right = true :=
  Tree.checkToFrom_close_eq box5188_15_gram56_run (by decide +kernel)

def box5188_15_gram52 : Tree 12 := .split 0 0x0 2 9 (158078026403057) box5188_15_gram53 box5188_15_gram56
private theorem box5188_15_gram52_checked : box5188_15_gram52.checkToFrom row5188Orientation.signs (fun _ => false) box5188_15_gram46_right = true :=
  Tree.checkToFrom_split_eq box5188_15_gram52_run box5188_15_gram52_left_eq box5188_15_gram52_right_eq box5188_15_gram53_checked box5188_15_gram56_checked

def box5188_15_gram46 : Tree 12 := .split 21 0x213042103210326121303210326121303210326121303210326121303210326121303210326121303210 3 9 (-100096392882303) box5188_15_gram47 box5188_15_gram52
theorem box5188_15_gram46_checked : box5188_15_gram46.checkToFrom row5188Orientation.signs (fun _ => false) box5188_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box5188_15_gram46_run box5188_15_gram46_left_eq box5188_15_gram46_right_eq box5188_15_gram47_checked box5188_15_gram52_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
