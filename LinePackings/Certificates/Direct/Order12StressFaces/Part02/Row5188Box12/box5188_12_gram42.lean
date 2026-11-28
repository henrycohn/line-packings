module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box12.Bounds

/-! # Gram checks for row 5188 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5188_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram0_right.bind (run row5188Orientation.signs 8 0x2130421032103261213032103261213032103261213032102130326121303210))).map Grid.toRows)
private def box5188_12_gram42_run0 : Option (Grid 12) := box5188_12_gram42_run0Rows.map Grid.ofRows
private theorem box5188_12_gram42_run0_eq : (box5188_12_gram0_right.bind (run row5188Orientation.signs 8 0x2130421032103261213032103261213032103261213032102130326121303210)) = box5188_12_gram42_run0 := by decide +kernel

private def box5188_12_gram42_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram42_run0.bind (run row5188Orientation.signs 8 0x21304210321032612130321032612130))).map Grid.toRows)
private def box5188_12_gram42_run8 : Option (Grid 12) := box5188_12_gram42_run8Rows.map Grid.ofRows
private theorem box5188_12_gram42_run8_eq : (box5188_12_gram42_run0.bind (run row5188Orientation.signs 8 0x21304210321032612130321032612130)) = box5188_12_gram42_run8 := by decide +kernel

private theorem box5188_12_gram42_run : box5188_12_gram0_right.bind (run row5188Orientation.signs 16 0x2130421032103261213032103261213032103261213032102130326121303210) = box5188_12_gram42_run8 :=
  run_from_eq row5188Orientation.signs 8 8 0x2130421032103261213032103261213032103261213032102130326121303210 box5188_12_gram42_run0_eq (box5188_12_gram42_run8_eq)

private def box5188_12_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_12_gram42_run8 0 0 3 9 (-99343692975062) false).map Grid.toRows)
private def box5188_12_gram42_left : Option (Grid 12) := box5188_12_gram42_leftRows.map Grid.ofRows
private theorem box5188_12_gram42_left_eq : splitChild? row5188Orientation.signs box5188_12_gram42_run8 0 0 3 9 (-99343692975062) false = box5188_12_gram42_left := by decide +kernel

private def box5188_12_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_12_gram42_run8 0 0 3 9 (-99343692975062) true).map Grid.toRows)
private def box5188_12_gram42_right : Option (Grid 12) := box5188_12_gram42_rightRows.map Grid.ofRows
private theorem box5188_12_gram42_right_eq : splitChild? row5188Orientation.signs box5188_12_gram42_run8 0 0 3 9 (-99343692975062) true = box5188_12_gram42_right := by decide +kernel

private theorem box5188_12_gram43_run : box5188_12_gram42_left.bind (run row5188Orientation.signs 0 0x0) = box5188_12_gram42_left :=
  run_from_zero row5188Orientation.signs 0 box5188_12_gram42_left

private def box5188_12_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_12_gram42_left 0 0 2 9 (159407277986785) false).map Grid.toRows)
private def box5188_12_gram43_left : Option (Grid 12) := box5188_12_gram43_leftRows.map Grid.ofRows
private theorem box5188_12_gram43_left_eq : splitChild? row5188Orientation.signs box5188_12_gram42_left 0 0 2 9 (159407277986785) false = box5188_12_gram43_left := by decide +kernel

private def box5188_12_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_12_gram42_left 0 0 2 9 (159407277986785) true).map Grid.toRows)
private def box5188_12_gram43_right : Option (Grid 12) := box5188_12_gram43_rightRows.map Grid.ofRows
private theorem box5188_12_gram43_right_eq : splitChild? row5188Orientation.signs box5188_12_gram42_left 0 0 2 9 (159407277986785) true = box5188_12_gram43_right := by decide +kernel

private def box5188_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram43_left.bind (run row5188Orientation.signs 2 0x72954295))).map Grid.toRows)
private def box5188_12_gram44_run0 : Option (Grid 12) := box5188_12_gram44_run0Rows.map Grid.ofRows
private theorem box5188_12_gram44_run0_eq : (box5188_12_gram43_left.bind (run row5188Orientation.signs 2 0x72954295)) = box5188_12_gram44_run0 := by decide +kernel

private theorem box5188_12_gram44_run : box5188_12_gram43_left.bind (run row5188Orientation.signs 2 0x72954295) = box5188_12_gram44_run0 :=
  box5188_12_gram44_run0_eq

private def box5188_12_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_12_gram44_run0 0 0 2 3 (85877157218119) false).map Grid.toRows)
private def box5188_12_gram44_left : Option (Grid 12) := box5188_12_gram44_leftRows.map Grid.ofRows
private theorem box5188_12_gram44_left_eq : splitChild? row5188Orientation.signs box5188_12_gram44_run0 0 0 2 3 (85877157218119) false = box5188_12_gram44_left := by decide +kernel

private def box5188_12_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_12_gram44_run0 0 0 2 3 (85877157218119) true).map Grid.toRows)
private def box5188_12_gram44_right : Option (Grid 12) := box5188_12_gram44_rightRows.map Grid.ofRows
private theorem box5188_12_gram44_right_eq : splitChild? row5188Orientation.signs box5188_12_gram44_run0 0 0 2 3 (85877157218119) true = box5188_12_gram44_right := by decide +kernel

private def box5188_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram44_left.bind (run row5188Orientation.signs 8 0x729575437243549243214230421053973261403193214321402161304210216353626032))).map Grid.toRows)
private def box5188_12_gram45_run0 : Option (Grid 12) := box5188_12_gram45_run0Rows.map Grid.ofRows
private theorem box5188_12_gram45_run0_eq : (box5188_12_gram44_left.bind (run row5188Orientation.signs 8 0x729575437243549243214230421053973261403193214321402161304210216353626032)) = box5188_12_gram45_run0 := by decide +kernel

private def box5188_12_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram45_run0.bind (run row5188Orientation.signs 8 0x7295754372435492432142304210539732614031))).map Grid.toRows)
private def box5188_12_gram45_run8 : Option (Grid 12) := box5188_12_gram45_run8Rows.map Grid.ofRows
private theorem box5188_12_gram45_run8_eq : (box5188_12_gram45_run0.bind (run row5188Orientation.signs 8 0x7295754372435492432142304210539732614031)) = box5188_12_gram45_run8 := by decide +kernel

private def box5188_12_gram45_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram45_run8.bind (run row5188Orientation.signs 2 0x72957543))).map Grid.toRows)
private def box5188_12_gram45_run16 : Option (Grid 12) := box5188_12_gram45_run16Rows.map Grid.ofRows
private theorem box5188_12_gram45_run16_eq : (box5188_12_gram45_run8.bind (run row5188Orientation.signs 2 0x72957543)) = box5188_12_gram45_run16 := by decide +kernel

private theorem box5188_12_gram45_run : box5188_12_gram44_left.bind (run row5188Orientation.signs 18 0x729575437243549243214230421053973261403193214321402161304210216353626032) = box5188_12_gram45_run16 :=
  run_from_eq row5188Orientation.signs 8 10 0x729575437243549243214230421053973261403193214321402161304210216353626032 box5188_12_gram45_run0_eq (run_from_eq row5188Orientation.signs 8 2 0x7295754372435492432142304210539732614031 box5188_12_gram45_run8_eq (box5188_12_gram45_run16_eq))

def box5188_12_gram45 : Tree 12 := .close 18 0x729575437243549243214230421053973261403193214321402161304210216353626032
private theorem box5188_12_gram45_checked : box5188_12_gram45.checkToFrom row5188Orientation.signs (fun _ => false) box5188_12_gram44_left = true :=
  Tree.checkToFrom_close_eq box5188_12_gram45_run (by decide +kernel)

private def box5188_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram44_right.bind (run row5188Orientation.signs 2 0x32412130))).map Grid.toRows)
private def box5188_12_gram46_run0 : Option (Grid 12) := box5188_12_gram46_run0Rows.map Grid.ofRows
private theorem box5188_12_gram46_run0_eq : (box5188_12_gram44_right.bind (run row5188Orientation.signs 2 0x32412130)) = box5188_12_gram46_run0 := by decide +kernel

private theorem box5188_12_gram46_run : box5188_12_gram44_right.bind (run row5188Orientation.signs 2 0x32412130) = box5188_12_gram46_run0 :=
  box5188_12_gram46_run0_eq

def box5188_12_gram46 : Tree 12 := .close 2 0x32412130
private theorem box5188_12_gram46_checked : box5188_12_gram46.checkToFrom row5188Orientation.signs (fun _ => false) box5188_12_gram44_right = true :=
  Tree.checkToFrom_close_eq box5188_12_gram46_run (by decide +kernel)

def box5188_12_gram44 : Tree 12 := .split 2 0x72954295 2 3 (85877157218119) box5188_12_gram45 box5188_12_gram46
private theorem box5188_12_gram44_checked : box5188_12_gram44.checkToFrom row5188Orientation.signs (fun _ => false) box5188_12_gram43_left = true :=
  Tree.checkToFrom_split_eq box5188_12_gram44_run box5188_12_gram44_left_eq box5188_12_gram44_right_eq box5188_12_gram45_checked box5188_12_gram46_checked

private def box5188_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram43_right.bind (run row5188Orientation.signs 3 0x603232414295))).map Grid.toRows)
private def box5188_12_gram47_run0 : Option (Grid 12) := box5188_12_gram47_run0Rows.map Grid.ofRows
private theorem box5188_12_gram47_run0_eq : (box5188_12_gram43_right.bind (run row5188Orientation.signs 3 0x603232414295)) = box5188_12_gram47_run0 := by decide +kernel

private theorem box5188_12_gram47_run : box5188_12_gram43_right.bind (run row5188Orientation.signs 3 0x603232414295) = box5188_12_gram47_run0 :=
  box5188_12_gram47_run0_eq

def box5188_12_gram47 : Tree 12 := .close 3 0x603232414295
private theorem box5188_12_gram47_checked : box5188_12_gram47.checkToFrom row5188Orientation.signs (fun _ => false) box5188_12_gram43_right = true :=
  Tree.checkToFrom_close_eq box5188_12_gram47_run (by decide +kernel)

def box5188_12_gram43 : Tree 12 := .split 0 0x0 2 9 (159407277986785) box5188_12_gram44 box5188_12_gram47
private theorem box5188_12_gram43_checked : box5188_12_gram43.checkToFrom row5188Orientation.signs (fun _ => false) box5188_12_gram42_left = true :=
  Tree.checkToFrom_split_eq box5188_12_gram43_run box5188_12_gram43_left_eq box5188_12_gram43_right_eq box5188_12_gram44_checked box5188_12_gram47_checked

private theorem box5188_12_gram48_run : box5188_12_gram42_right.bind (run row5188Orientation.signs 0 0x0) = box5188_12_gram42_right :=
  run_from_zero row5188Orientation.signs 0 box5188_12_gram42_right

private def box5188_12_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_12_gram42_right 0 0 2 9 (159407277986785) false).map Grid.toRows)
private def box5188_12_gram48_left : Option (Grid 12) := box5188_12_gram48_leftRows.map Grid.ofRows
private theorem box5188_12_gram48_left_eq : splitChild? row5188Orientation.signs box5188_12_gram42_right 0 0 2 9 (159407277986785) false = box5188_12_gram48_left := by decide +kernel

private def box5188_12_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_12_gram42_right 0 0 2 9 (159407277986785) true).map Grid.toRows)
private def box5188_12_gram48_right : Option (Grid 12) := box5188_12_gram48_rightRows.map Grid.ofRows
private theorem box5188_12_gram48_right_eq : splitChild? row5188Orientation.signs box5188_12_gram42_right 0 0 2 9 (159407277986785) true = box5188_12_gram48_right := by decide +kernel

private def box5188_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram48_left.bind (run row5188Orientation.signs 2 0x72954295))).map Grid.toRows)
private def box5188_12_gram49_run0 : Option (Grid 12) := box5188_12_gram49_run0Rows.map Grid.ofRows
private theorem box5188_12_gram49_run0_eq : (box5188_12_gram48_left.bind (run row5188Orientation.signs 2 0x72954295)) = box5188_12_gram49_run0 := by decide +kernel

private theorem box5188_12_gram49_run : box5188_12_gram48_left.bind (run row5188Orientation.signs 2 0x72954295) = box5188_12_gram49_run0 :=
  box5188_12_gram49_run0_eq

private def box5188_12_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_12_gram49_run0 0 0 2 3 (85844007689691) false).map Grid.toRows)
private def box5188_12_gram49_left : Option (Grid 12) := box5188_12_gram49_leftRows.map Grid.ofRows
private theorem box5188_12_gram49_left_eq : splitChild? row5188Orientation.signs box5188_12_gram49_run0 0 0 2 3 (85844007689691) false = box5188_12_gram49_left := by decide +kernel

private def box5188_12_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_12_gram49_run0 0 0 2 3 (85844007689691) true).map Grid.toRows)
private def box5188_12_gram49_right : Option (Grid 12) := box5188_12_gram49_rightRows.map Grid.ofRows
private theorem box5188_12_gram49_right_eq : splitChild? row5188Orientation.signs box5188_12_gram49_run0 0 0 2 3 (85844007689691) true = box5188_12_gram49_right := by decide +kernel

private def box5188_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram49_left.bind (run row5188Orientation.signs 8 0x7295724375424321754042307243549250626032326140314321427072404210216340314321402172302130))).map Grid.toRows)
private def box5188_12_gram50_run0 : Option (Grid 12) := box5188_12_gram50_run0Rows.map Grid.ofRows
private theorem box5188_12_gram50_run0_eq : (box5188_12_gram49_left.bind (run row5188Orientation.signs 8 0x7295724375424321754042307243549250626032326140314321427072404210216340314321402172302130)) = box5188_12_gram50_run0 := by decide +kernel

private def box5188_12_gram50_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram50_run0.bind (run row5188Orientation.signs 8 0x72957243754243217540423072435492506260323261403143214270))).map Grid.toRows)
private def box5188_12_gram50_run8 : Option (Grid 12) := box5188_12_gram50_run8Rows.map Grid.ofRows
private theorem box5188_12_gram50_run8_eq : (box5188_12_gram50_run0.bind (run row5188Orientation.signs 8 0x72957243754243217540423072435492506260323261403143214270)) = box5188_12_gram50_run8 := by decide +kernel

private def box5188_12_gram50_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram50_run8.bind (run row5188Orientation.signs 6 0x729572437542432175404230))).map Grid.toRows)
private def box5188_12_gram50_run16 : Option (Grid 12) := box5188_12_gram50_run16Rows.map Grid.ofRows
private theorem box5188_12_gram50_run16_eq : (box5188_12_gram50_run8.bind (run row5188Orientation.signs 6 0x729572437542432175404230)) = box5188_12_gram50_run16 := by decide +kernel

private theorem box5188_12_gram50_run : box5188_12_gram49_left.bind (run row5188Orientation.signs 22 0x7295724375424321754042307243549250626032326140314321427072404210216340314321402172302130) = box5188_12_gram50_run16 :=
  run_from_eq row5188Orientation.signs 8 14 0x7295724375424321754042307243549250626032326140314321427072404210216340314321402172302130 box5188_12_gram50_run0_eq (run_from_eq row5188Orientation.signs 8 6 0x72957243754243217540423072435492506260323261403143214270 box5188_12_gram50_run8_eq (box5188_12_gram50_run16_eq))

def box5188_12_gram50 : Tree 12 := .close 22 0x7295724375424321754042307243549250626032326140314321427072404210216340314321402172302130
private theorem box5188_12_gram50_checked : box5188_12_gram50.checkToFrom row5188Orientation.signs (fun _ => false) box5188_12_gram49_left = true :=
  Tree.checkToFrom_close_eq box5188_12_gram50_run (by decide +kernel)

private def box5188_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram49_right.bind (run row5188Orientation.signs 2 0x32412130))).map Grid.toRows)
private def box5188_12_gram51_run0 : Option (Grid 12) := box5188_12_gram51_run0Rows.map Grid.ofRows
private theorem box5188_12_gram51_run0_eq : (box5188_12_gram49_right.bind (run row5188Orientation.signs 2 0x32412130)) = box5188_12_gram51_run0 := by decide +kernel

private theorem box5188_12_gram51_run : box5188_12_gram49_right.bind (run row5188Orientation.signs 2 0x32412130) = box5188_12_gram51_run0 :=
  box5188_12_gram51_run0_eq

def box5188_12_gram51 : Tree 12 := .close 2 0x32412130
private theorem box5188_12_gram51_checked : box5188_12_gram51.checkToFrom row5188Orientation.signs (fun _ => false) box5188_12_gram49_right = true :=
  Tree.checkToFrom_close_eq box5188_12_gram51_run (by decide +kernel)

def box5188_12_gram49 : Tree 12 := .split 2 0x72954295 2 3 (85844007689691) box5188_12_gram50 box5188_12_gram51
private theorem box5188_12_gram49_checked : box5188_12_gram49.checkToFrom row5188Orientation.signs (fun _ => false) box5188_12_gram48_left = true :=
  Tree.checkToFrom_split_eq box5188_12_gram49_run box5188_12_gram49_left_eq box5188_12_gram49_right_eq box5188_12_gram50_checked box5188_12_gram51_checked

private def box5188_12_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_12_gram48_right.bind (run row5188Orientation.signs 3 0x603232414295))).map Grid.toRows)
private def box5188_12_gram52_run0 : Option (Grid 12) := box5188_12_gram52_run0Rows.map Grid.ofRows
private theorem box5188_12_gram52_run0_eq : (box5188_12_gram48_right.bind (run row5188Orientation.signs 3 0x603232414295)) = box5188_12_gram52_run0 := by decide +kernel

private theorem box5188_12_gram52_run : box5188_12_gram48_right.bind (run row5188Orientation.signs 3 0x603232414295) = box5188_12_gram52_run0 :=
  box5188_12_gram52_run0_eq

def box5188_12_gram52 : Tree 12 := .close 3 0x603232414295
private theorem box5188_12_gram52_checked : box5188_12_gram52.checkToFrom row5188Orientation.signs (fun _ => false) box5188_12_gram48_right = true :=
  Tree.checkToFrom_close_eq box5188_12_gram52_run (by decide +kernel)

def box5188_12_gram48 : Tree 12 := .split 0 0x0 2 9 (159407277986785) box5188_12_gram49 box5188_12_gram52
private theorem box5188_12_gram48_checked : box5188_12_gram48.checkToFrom row5188Orientation.signs (fun _ => false) box5188_12_gram42_right = true :=
  Tree.checkToFrom_split_eq box5188_12_gram48_run box5188_12_gram48_left_eq box5188_12_gram48_right_eq box5188_12_gram49_checked box5188_12_gram52_checked

def box5188_12_gram42 : Tree 12 := .split 16 0x2130421032103261213032103261213032103261213032102130326121303210 3 9 (-99343692975062) box5188_12_gram43 box5188_12_gram48
theorem box5188_12_gram42_checked : box5188_12_gram42.checkToFrom row5188Orientation.signs (fun _ => false) box5188_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box5188_12_gram42_run box5188_12_gram42_left_eq box5188_12_gram42_right_eq box5188_12_gram43_checked box5188_12_gram48_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
