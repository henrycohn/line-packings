module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box13.Bounds

/-! # Gram checks for row 5188 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5188_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram0_right.bind (run row5188Orientation.signs 8 0x213042103210326121303210326121303210326121303210326121303210326121303210))).map Grid.toRows)
private def box5188_13_gram44_run0 : Option (Grid 12) := box5188_13_gram44_run0Rows.map Grid.ofRows
private theorem box5188_13_gram44_run0_eq : (box5188_13_gram0_right.bind (run row5188Orientation.signs 8 0x213042103210326121303210326121303210326121303210326121303210326121303210)) = box5188_13_gram44_run0 := by decide +kernel

private def box5188_13_gram44_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram44_run0.bind (run row5188Orientation.signs 8 0x2130421032103261213032103261213032103261))).map Grid.toRows)
private def box5188_13_gram44_run8 : Option (Grid 12) := box5188_13_gram44_run8Rows.map Grid.ofRows
private theorem box5188_13_gram44_run8_eq : (box5188_13_gram44_run0.bind (run row5188Orientation.signs 8 0x2130421032103261213032103261213032103261)) = box5188_13_gram44_run8 := by decide +kernel

private def box5188_13_gram44_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram44_run8.bind (run row5188Orientation.signs 2 0x21304210))).map Grid.toRows)
private def box5188_13_gram44_run16 : Option (Grid 12) := box5188_13_gram44_run16Rows.map Grid.ofRows
private theorem box5188_13_gram44_run16_eq : (box5188_13_gram44_run8.bind (run row5188Orientation.signs 2 0x21304210)) = box5188_13_gram44_run16 := by decide +kernel

private theorem box5188_13_gram44_run : box5188_13_gram0_right.bind (run row5188Orientation.signs 18 0x213042103210326121303210326121303210326121303210326121303210326121303210) = box5188_13_gram44_run16 :=
  run_from_eq row5188Orientation.signs 8 10 0x213042103210326121303210326121303210326121303210326121303210326121303210 box5188_13_gram44_run0_eq (run_from_eq row5188Orientation.signs 8 2 0x2130421032103261213032103261213032103261 box5188_13_gram44_run8_eq (box5188_13_gram44_run16_eq))

private def box5188_13_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_13_gram44_run16 0 0 3 9 (-99589613514045) false).map Grid.toRows)
private def box5188_13_gram44_left : Option (Grid 12) := box5188_13_gram44_leftRows.map Grid.ofRows
private theorem box5188_13_gram44_left_eq : splitChild? row5188Orientation.signs box5188_13_gram44_run16 0 0 3 9 (-99589613514045) false = box5188_13_gram44_left := by decide +kernel

private def box5188_13_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_13_gram44_run16 0 0 3 9 (-99589613514045) true).map Grid.toRows)
private def box5188_13_gram44_right : Option (Grid 12) := box5188_13_gram44_rightRows.map Grid.ofRows
private theorem box5188_13_gram44_right_eq : splitChild? row5188Orientation.signs box5188_13_gram44_run16 0 0 3 9 (-99589613514045) true = box5188_13_gram44_right := by decide +kernel

private theorem box5188_13_gram45_run : box5188_13_gram44_left.bind (run row5188Orientation.signs 0 0x0) = box5188_13_gram44_left :=
  run_from_zero row5188Orientation.signs 0 box5188_13_gram44_left

private def box5188_13_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_13_gram44_left 0 0 2 9 (158974129434860) false).map Grid.toRows)
private def box5188_13_gram45_left : Option (Grid 12) := box5188_13_gram45_leftRows.map Grid.ofRows
private theorem box5188_13_gram45_left_eq : splitChild? row5188Orientation.signs box5188_13_gram44_left 0 0 2 9 (158974129434860) false = box5188_13_gram45_left := by decide +kernel

private def box5188_13_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_13_gram44_left 0 0 2 9 (158974129434860) true).map Grid.toRows)
private def box5188_13_gram45_right : Option (Grid 12) := box5188_13_gram45_rightRows.map Grid.ofRows
private theorem box5188_13_gram45_right_eq : splitChild? row5188Orientation.signs box5188_13_gram44_left 0 0 2 9 (158974129434860) true = box5188_13_gram45_right := by decide +kernel

private def box5188_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram45_left.bind (run row5188Orientation.signs 2 0x72954295))).map Grid.toRows)
private def box5188_13_gram46_run0 : Option (Grid 12) := box5188_13_gram46_run0Rows.map Grid.ofRows
private theorem box5188_13_gram46_run0_eq : (box5188_13_gram45_left.bind (run row5188Orientation.signs 2 0x72954295)) = box5188_13_gram46_run0 := by decide +kernel

private theorem box5188_13_gram46_run : box5188_13_gram45_left.bind (run row5188Orientation.signs 2 0x72954295) = box5188_13_gram46_run0 :=
  box5188_13_gram46_run0_eq

private def box5188_13_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_13_gram46_run0 0 0 2 3 (86669642831476) false).map Grid.toRows)
private def box5188_13_gram46_left : Option (Grid 12) := box5188_13_gram46_leftRows.map Grid.ofRows
private theorem box5188_13_gram46_left_eq : splitChild? row5188Orientation.signs box5188_13_gram46_run0 0 0 2 3 (86669642831476) false = box5188_13_gram46_left := by decide +kernel

private def box5188_13_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_13_gram46_run0 0 0 2 3 (86669642831476) true).map Grid.toRows)
private def box5188_13_gram46_right : Option (Grid 12) := box5188_13_gram46_rightRows.map Grid.ofRows
private theorem box5188_13_gram46_right_eq : splitChild? row5188Orientation.signs box5188_13_gram46_run0 0 0 2 3 (86669642831476) true = box5188_13_gram46_right := by decide +kernel

private def box5188_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram46_left.bind (run row5188Orientation.signs 8 0x72957543924372435492432142304210326140314321421053972163536261324031932143212130))).map Grid.toRows)
private def box5188_13_gram47_run0 : Option (Grid 12) := box5188_13_gram47_run0Rows.map Grid.ofRows
private theorem box5188_13_gram47_run0_eq : (box5188_13_gram46_left.bind (run row5188Orientation.signs 8 0x72957543924372435492432142304210326140314321421053972163536261324031932143212130)) = box5188_13_gram47_run0 := by decide +kernel

private def box5188_13_gram47_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram47_run0.bind (run row5188Orientation.signs 8 0x729575439243724354924321423042103261403143214210))).map Grid.toRows)
private def box5188_13_gram47_run8 : Option (Grid 12) := box5188_13_gram47_run8Rows.map Grid.ofRows
private theorem box5188_13_gram47_run8_eq : (box5188_13_gram47_run0.bind (run row5188Orientation.signs 8 0x729575439243724354924321423042103261403143214210)) = box5188_13_gram47_run8 := by decide +kernel

private def box5188_13_gram47_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram47_run8.bind (run row5188Orientation.signs 4 0x7295754392437243))).map Grid.toRows)
private def box5188_13_gram47_run16 : Option (Grid 12) := box5188_13_gram47_run16Rows.map Grid.ofRows
private theorem box5188_13_gram47_run16_eq : (box5188_13_gram47_run8.bind (run row5188Orientation.signs 4 0x7295754392437243)) = box5188_13_gram47_run16 := by decide +kernel

private theorem box5188_13_gram47_run : box5188_13_gram46_left.bind (run row5188Orientation.signs 20 0x72957543924372435492432142304210326140314321421053972163536261324031932143212130) = box5188_13_gram47_run16 :=
  run_from_eq row5188Orientation.signs 8 12 0x72957543924372435492432142304210326140314321421053972163536261324031932143212130 box5188_13_gram47_run0_eq (run_from_eq row5188Orientation.signs 8 4 0x729575439243724354924321423042103261403143214210 box5188_13_gram47_run8_eq (box5188_13_gram47_run16_eq))

def box5188_13_gram47 : Tree 12 := .close 20 0x72957543924372435492432142304210326140314321421053972163536261324031932143212130
private theorem box5188_13_gram47_checked : box5188_13_gram47.checkToFrom row5188Orientation.signs (fun _ => false) box5188_13_gram46_left = true :=
  Tree.checkToFrom_close_eq box5188_13_gram47_run (by decide +kernel)

private def box5188_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram46_right.bind (run row5188Orientation.signs 2 0x32412130))).map Grid.toRows)
private def box5188_13_gram48_run0 : Option (Grid 12) := box5188_13_gram48_run0Rows.map Grid.ofRows
private theorem box5188_13_gram48_run0_eq : (box5188_13_gram46_right.bind (run row5188Orientation.signs 2 0x32412130)) = box5188_13_gram48_run0 := by decide +kernel

private theorem box5188_13_gram48_run : box5188_13_gram46_right.bind (run row5188Orientation.signs 2 0x32412130) = box5188_13_gram48_run0 :=
  box5188_13_gram48_run0_eq

def box5188_13_gram48 : Tree 12 := .close 2 0x32412130
private theorem box5188_13_gram48_checked : box5188_13_gram48.checkToFrom row5188Orientation.signs (fun _ => false) box5188_13_gram46_right = true :=
  Tree.checkToFrom_close_eq box5188_13_gram48_run (by decide +kernel)

def box5188_13_gram46 : Tree 12 := .split 2 0x72954295 2 3 (86669642831476) box5188_13_gram47 box5188_13_gram48
private theorem box5188_13_gram46_checked : box5188_13_gram46.checkToFrom row5188Orientation.signs (fun _ => false) box5188_13_gram45_left = true :=
  Tree.checkToFrom_split_eq box5188_13_gram46_run box5188_13_gram46_left_eq box5188_13_gram46_right_eq box5188_13_gram47_checked box5188_13_gram48_checked

private def box5188_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram45_right.bind (run row5188Orientation.signs 3 0x603232414293))).map Grid.toRows)
private def box5188_13_gram49_run0 : Option (Grid 12) := box5188_13_gram49_run0Rows.map Grid.ofRows
private theorem box5188_13_gram49_run0_eq : (box5188_13_gram45_right.bind (run row5188Orientation.signs 3 0x603232414293)) = box5188_13_gram49_run0 := by decide +kernel

private theorem box5188_13_gram49_run : box5188_13_gram45_right.bind (run row5188Orientation.signs 3 0x603232414293) = box5188_13_gram49_run0 :=
  box5188_13_gram49_run0_eq

def box5188_13_gram49 : Tree 12 := .close 3 0x603232414293
private theorem box5188_13_gram49_checked : box5188_13_gram49.checkToFrom row5188Orientation.signs (fun _ => false) box5188_13_gram45_right = true :=
  Tree.checkToFrom_close_eq box5188_13_gram49_run (by decide +kernel)

def box5188_13_gram45 : Tree 12 := .split 0 0x0 2 9 (158974129434860) box5188_13_gram46 box5188_13_gram49
private theorem box5188_13_gram45_checked : box5188_13_gram45.checkToFrom row5188Orientation.signs (fun _ => false) box5188_13_gram44_left = true :=
  Tree.checkToFrom_split_eq box5188_13_gram45_run box5188_13_gram45_left_eq box5188_13_gram45_right_eq box5188_13_gram46_checked box5188_13_gram49_checked

private theorem box5188_13_gram50_run : box5188_13_gram44_right.bind (run row5188Orientation.signs 0 0x0) = box5188_13_gram44_right :=
  run_from_zero row5188Orientation.signs 0 box5188_13_gram44_right

private def box5188_13_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_13_gram44_right 0 0 2 9 (158974129434860) false).map Grid.toRows)
private def box5188_13_gram50_left : Option (Grid 12) := box5188_13_gram50_leftRows.map Grid.ofRows
private theorem box5188_13_gram50_left_eq : splitChild? row5188Orientation.signs box5188_13_gram44_right 0 0 2 9 (158974129434860) false = box5188_13_gram50_left := by decide +kernel

private def box5188_13_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_13_gram44_right 0 0 2 9 (158974129434860) true).map Grid.toRows)
private def box5188_13_gram50_right : Option (Grid 12) := box5188_13_gram50_rightRows.map Grid.ofRows
private theorem box5188_13_gram50_right_eq : splitChild? row5188Orientation.signs box5188_13_gram44_right 0 0 2 9 (158974129434860) true = box5188_13_gram50_right := by decide +kernel

private def box5188_13_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram50_left.bind (run row5188Orientation.signs 2 0x72954295))).map Grid.toRows)
private def box5188_13_gram51_run0 : Option (Grid 12) := box5188_13_gram51_run0Rows.map Grid.ofRows
private theorem box5188_13_gram51_run0_eq : (box5188_13_gram50_left.bind (run row5188Orientation.signs 2 0x72954295)) = box5188_13_gram51_run0 := by decide +kernel

private theorem box5188_13_gram51_run : box5188_13_gram50_left.bind (run row5188Orientation.signs 2 0x72954295) = box5188_13_gram51_run0 :=
  box5188_13_gram51_run0_eq

private def box5188_13_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_13_gram51_run0 0 0 2 3 (86627610992118) false).map Grid.toRows)
private def box5188_13_gram51_left : Option (Grid 12) := box5188_13_gram51_leftRows.map Grid.ofRows
private theorem box5188_13_gram51_left_eq : splitChild? row5188Orientation.signs box5188_13_gram51_run0 0 0 2 3 (86627610992118) false = box5188_13_gram51_left := by decide +kernel

private def box5188_13_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_13_gram51_run0 0 0 2 3 (86627610992118) true).map Grid.toRows)
private def box5188_13_gram51_right : Option (Grid 12) := box5188_13_gram51_rightRows.map Grid.ofRows
private theorem box5188_13_gram51_right_eq : splitChild? row5188Orientation.signs box5188_13_gram51_run0 0 0 2 3 (86627610992118) true = box5188_13_gram51_right := by decide +kernel

private def box5188_13_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram51_left.bind (run row5188Orientation.signs 8 0x7295724375424321754042307243549250626032326140314321427072404210216340314321402172302130))).map Grid.toRows)
private def box5188_13_gram52_run0 : Option (Grid 12) := box5188_13_gram52_run0Rows.map Grid.ofRows
private theorem box5188_13_gram52_run0_eq : (box5188_13_gram51_left.bind (run row5188Orientation.signs 8 0x7295724375424321754042307243549250626032326140314321427072404210216340314321402172302130)) = box5188_13_gram52_run0 := by decide +kernel

private def box5188_13_gram52_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram52_run0.bind (run row5188Orientation.signs 8 0x72957243754243217540423072435492506260323261403143214270))).map Grid.toRows)
private def box5188_13_gram52_run8 : Option (Grid 12) := box5188_13_gram52_run8Rows.map Grid.ofRows
private theorem box5188_13_gram52_run8_eq : (box5188_13_gram52_run0.bind (run row5188Orientation.signs 8 0x72957243754243217540423072435492506260323261403143214270)) = box5188_13_gram52_run8 := by decide +kernel

private def box5188_13_gram52_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram52_run8.bind (run row5188Orientation.signs 6 0x729572437542432175404230))).map Grid.toRows)
private def box5188_13_gram52_run16 : Option (Grid 12) := box5188_13_gram52_run16Rows.map Grid.ofRows
private theorem box5188_13_gram52_run16_eq : (box5188_13_gram52_run8.bind (run row5188Orientation.signs 6 0x729572437542432175404230)) = box5188_13_gram52_run16 := by decide +kernel

private theorem box5188_13_gram52_run : box5188_13_gram51_left.bind (run row5188Orientation.signs 22 0x7295724375424321754042307243549250626032326140314321427072404210216340314321402172302130) = box5188_13_gram52_run16 :=
  run_from_eq row5188Orientation.signs 8 14 0x7295724375424321754042307243549250626032326140314321427072404210216340314321402172302130 box5188_13_gram52_run0_eq (run_from_eq row5188Orientation.signs 8 6 0x72957243754243217540423072435492506260323261403143214270 box5188_13_gram52_run8_eq (box5188_13_gram52_run16_eq))

def box5188_13_gram52 : Tree 12 := .close 22 0x7295724375424321754042307243549250626032326140314321427072404210216340314321402172302130
private theorem box5188_13_gram52_checked : box5188_13_gram52.checkToFrom row5188Orientation.signs (fun _ => false) box5188_13_gram51_left = true :=
  Tree.checkToFrom_close_eq box5188_13_gram52_run (by decide +kernel)

private def box5188_13_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram51_right.bind (run row5188Orientation.signs 2 0x32412130))).map Grid.toRows)
private def box5188_13_gram53_run0 : Option (Grid 12) := box5188_13_gram53_run0Rows.map Grid.ofRows
private theorem box5188_13_gram53_run0_eq : (box5188_13_gram51_right.bind (run row5188Orientation.signs 2 0x32412130)) = box5188_13_gram53_run0 := by decide +kernel

private theorem box5188_13_gram53_run : box5188_13_gram51_right.bind (run row5188Orientation.signs 2 0x32412130) = box5188_13_gram53_run0 :=
  box5188_13_gram53_run0_eq

def box5188_13_gram53 : Tree 12 := .close 2 0x32412130
private theorem box5188_13_gram53_checked : box5188_13_gram53.checkToFrom row5188Orientation.signs (fun _ => false) box5188_13_gram51_right = true :=
  Tree.checkToFrom_close_eq box5188_13_gram53_run (by decide +kernel)

def box5188_13_gram51 : Tree 12 := .split 2 0x72954295 2 3 (86627610992118) box5188_13_gram52 box5188_13_gram53
private theorem box5188_13_gram51_checked : box5188_13_gram51.checkToFrom row5188Orientation.signs (fun _ => false) box5188_13_gram50_left = true :=
  Tree.checkToFrom_split_eq box5188_13_gram51_run box5188_13_gram51_left_eq box5188_13_gram51_right_eq box5188_13_gram52_checked box5188_13_gram53_checked

private def box5188_13_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_13_gram50_right.bind (run row5188Orientation.signs 3 0x603232414295))).map Grid.toRows)
private def box5188_13_gram54_run0 : Option (Grid 12) := box5188_13_gram54_run0Rows.map Grid.ofRows
private theorem box5188_13_gram54_run0_eq : (box5188_13_gram50_right.bind (run row5188Orientation.signs 3 0x603232414295)) = box5188_13_gram54_run0 := by decide +kernel

private theorem box5188_13_gram54_run : box5188_13_gram50_right.bind (run row5188Orientation.signs 3 0x603232414295) = box5188_13_gram54_run0 :=
  box5188_13_gram54_run0_eq

def box5188_13_gram54 : Tree 12 := .close 3 0x603232414295
private theorem box5188_13_gram54_checked : box5188_13_gram54.checkToFrom row5188Orientation.signs (fun _ => false) box5188_13_gram50_right = true :=
  Tree.checkToFrom_close_eq box5188_13_gram54_run (by decide +kernel)

def box5188_13_gram50 : Tree 12 := .split 0 0x0 2 9 (158974129434860) box5188_13_gram51 box5188_13_gram54
private theorem box5188_13_gram50_checked : box5188_13_gram50.checkToFrom row5188Orientation.signs (fun _ => false) box5188_13_gram44_right = true :=
  Tree.checkToFrom_split_eq box5188_13_gram50_run box5188_13_gram50_left_eq box5188_13_gram50_right_eq box5188_13_gram51_checked box5188_13_gram54_checked

def box5188_13_gram44 : Tree 12 := .split 18 0x213042103210326121303210326121303210326121303210326121303210326121303210 3 9 (-99589613514045) box5188_13_gram45 box5188_13_gram50
theorem box5188_13_gram44_checked : box5188_13_gram44.checkToFrom row5188Orientation.signs (fun _ => false) box5188_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box5188_13_gram44_run box5188_13_gram44_left_eq box5188_13_gram44_right_eq box5188_13_gram45_checked box5188_13_gram50_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
