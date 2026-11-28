module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part02.Row5188Box11.Bounds

/-! # Gram checks for row 5188 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5188_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram0_right.bind (run row5188Orientation.signs 8 0x21303210326121303210326121303210326121303210326121303210326121303210))).map Grid.toRows)
private def box5188_11_gram40_run0 : Option (Grid 12) := box5188_11_gram40_run0Rows.map Grid.ofRows
private theorem box5188_11_gram40_run0_eq : (box5188_11_gram0_right.bind (run row5188Orientation.signs 8 0x21303210326121303210326121303210326121303210326121303210326121303210)) = box5188_11_gram40_run0 := by decide +kernel

private def box5188_11_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram40_run0.bind (run row5188Orientation.signs 8 0x213032103261213032103261213032103261))).map Grid.toRows)
private def box5188_11_gram40_run8 : Option (Grid 12) := box5188_11_gram40_run8Rows.map Grid.ofRows
private theorem box5188_11_gram40_run8_eq : (box5188_11_gram40_run0.bind (run row5188Orientation.signs 8 0x213032103261213032103261213032103261)) = box5188_11_gram40_run8 := by decide +kernel

private def box5188_11_gram40_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram40_run8.bind (run row5188Orientation.signs 1 0x2130))).map Grid.toRows)
private def box5188_11_gram40_run16 : Option (Grid 12) := box5188_11_gram40_run16Rows.map Grid.ofRows
private theorem box5188_11_gram40_run16_eq : (box5188_11_gram40_run8.bind (run row5188Orientation.signs 1 0x2130)) = box5188_11_gram40_run16 := by decide +kernel

private theorem box5188_11_gram40_run : box5188_11_gram0_right.bind (run row5188Orientation.signs 17 0x21303210326121303210326121303210326121303210326121303210326121303210) = box5188_11_gram40_run16 :=
  run_from_eq row5188Orientation.signs 8 9 0x21303210326121303210326121303210326121303210326121303210326121303210 box5188_11_gram40_run0_eq (run_from_eq row5188Orientation.signs 8 1 0x213032103261213032103261213032103261 box5188_11_gram40_run8_eq (box5188_11_gram40_run16_eq))

private def box5188_11_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_11_gram40_run16 0 0 3 9 (-99102454275842) false).map Grid.toRows)
private def box5188_11_gram40_left : Option (Grid 12) := box5188_11_gram40_leftRows.map Grid.ofRows
private theorem box5188_11_gram40_left_eq : splitChild? row5188Orientation.signs box5188_11_gram40_run16 0 0 3 9 (-99102454275842) false = box5188_11_gram40_left := by decide +kernel

private def box5188_11_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_11_gram40_run16 0 0 3 9 (-99102454275842) true).map Grid.toRows)
private def box5188_11_gram40_right : Option (Grid 12) := box5188_11_gram40_rightRows.map Grid.ofRows
private theorem box5188_11_gram40_right_eq : splitChild? row5188Orientation.signs box5188_11_gram40_run16 0 0 3 9 (-99102454275842) true = box5188_11_gram40_right := by decide +kernel

private theorem box5188_11_gram41_run : box5188_11_gram40_left.bind (run row5188Orientation.signs 0 0x0) = box5188_11_gram40_left :=
  run_from_zero row5188Orientation.signs 0 box5188_11_gram40_left

private def box5188_11_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_11_gram40_left 0 0 2 9 (159830800097917) false).map Grid.toRows)
private def box5188_11_gram41_left : Option (Grid 12) := box5188_11_gram41_leftRows.map Grid.ofRows
private theorem box5188_11_gram41_left_eq : splitChild? row5188Orientation.signs box5188_11_gram40_left 0 0 2 9 (159830800097917) false = box5188_11_gram41_left := by decide +kernel

private def box5188_11_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_11_gram40_left 0 0 2 9 (159830800097917) true).map Grid.toRows)
private def box5188_11_gram41_right : Option (Grid 12) := box5188_11_gram41_rightRows.map Grid.ofRows
private theorem box5188_11_gram41_right_eq : splitChild? row5188Orientation.signs box5188_11_gram40_left 0 0 2 9 (159830800097917) true = box5188_11_gram41_right := by decide +kernel

private def box5188_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram41_left.bind (run row5188Orientation.signs 2 0x72954295))).map Grid.toRows)
private def box5188_11_gram42_run0 : Option (Grid 12) := box5188_11_gram42_run0Rows.map Grid.ofRows
private theorem box5188_11_gram42_run0_eq : (box5188_11_gram41_left.bind (run row5188Orientation.signs 2 0x72954295)) = box5188_11_gram42_run0 := by decide +kernel

private theorem box5188_11_gram42_run : box5188_11_gram41_left.bind (run row5188Orientation.signs 2 0x72954295) = box5188_11_gram42_run0 :=
  box5188_11_gram42_run0_eq

private def box5188_11_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_11_gram42_run0 0 0 2 3 (85088416181214) false).map Grid.toRows)
private def box5188_11_gram42_left : Option (Grid 12) := box5188_11_gram42_leftRows.map Grid.ofRows
private theorem box5188_11_gram42_left_eq : splitChild? row5188Orientation.signs box5188_11_gram42_run0 0 0 2 3 (85088416181214) false = box5188_11_gram42_left := by decide +kernel

private def box5188_11_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_11_gram42_run0 0 0 2 3 (85088416181214) true).map Grid.toRows)
private def box5188_11_gram42_right : Option (Grid 12) := box5188_11_gram42_rightRows.map Grid.ofRows
private theorem box5188_11_gram42_right_eq : splitChild? row5188Orientation.signs box5188_11_gram42_run0 0 0 2 3 (85088416181214) true = box5188_11_gram42_right := by decide +kernel

private def box5188_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram42_left.bind (run row5188Orientation.signs 8 0x7295754372435492432142304210539732614031932143214021421021635362))).map Grid.toRows)
private def box5188_11_gram43_run0 : Option (Grid 12) := box5188_11_gram43_run0Rows.map Grid.ofRows
private theorem box5188_11_gram43_run0_eq : (box5188_11_gram42_left.bind (run row5188Orientation.signs 8 0x7295754372435492432142304210539732614031932143214021421021635362)) = box5188_11_gram43_run0 := by decide +kernel

private def box5188_11_gram43_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram43_run0.bind (run row5188Orientation.signs 8 0x72957543724354924321423042105397))).map Grid.toRows)
private def box5188_11_gram43_run8 : Option (Grid 12) := box5188_11_gram43_run8Rows.map Grid.ofRows
private theorem box5188_11_gram43_run8_eq : (box5188_11_gram43_run0.bind (run row5188Orientation.signs 8 0x72957543724354924321423042105397)) = box5188_11_gram43_run8 := by decide +kernel

private theorem box5188_11_gram43_run : box5188_11_gram42_left.bind (run row5188Orientation.signs 16 0x7295754372435492432142304210539732614031932143214021421021635362) = box5188_11_gram43_run8 :=
  run_from_eq row5188Orientation.signs 8 8 0x7295754372435492432142304210539732614031932143214021421021635362 box5188_11_gram43_run0_eq (box5188_11_gram43_run8_eq)

def box5188_11_gram43 : Tree 12 := .close 16 0x7295754372435492432142304210539732614031932143214021421021635362
private theorem box5188_11_gram43_checked : box5188_11_gram43.checkToFrom row5188Orientation.signs (fun _ => false) box5188_11_gram42_left = true :=
  Tree.checkToFrom_close_eq box5188_11_gram43_run (by decide +kernel)

private def box5188_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram42_right.bind (run row5188Orientation.signs 2 0x32412130))).map Grid.toRows)
private def box5188_11_gram44_run0 : Option (Grid 12) := box5188_11_gram44_run0Rows.map Grid.ofRows
private theorem box5188_11_gram44_run0_eq : (box5188_11_gram42_right.bind (run row5188Orientation.signs 2 0x32412130)) = box5188_11_gram44_run0 := by decide +kernel

private theorem box5188_11_gram44_run : box5188_11_gram42_right.bind (run row5188Orientation.signs 2 0x32412130) = box5188_11_gram44_run0 :=
  box5188_11_gram44_run0_eq

def box5188_11_gram44 : Tree 12 := .close 2 0x32412130
private theorem box5188_11_gram44_checked : box5188_11_gram44.checkToFrom row5188Orientation.signs (fun _ => false) box5188_11_gram42_right = true :=
  Tree.checkToFrom_close_eq box5188_11_gram44_run (by decide +kernel)

def box5188_11_gram42 : Tree 12 := .split 2 0x72954295 2 3 (85088416181214) box5188_11_gram43 box5188_11_gram44
private theorem box5188_11_gram42_checked : box5188_11_gram42.checkToFrom row5188Orientation.signs (fun _ => false) box5188_11_gram41_left = true :=
  Tree.checkToFrom_split_eq box5188_11_gram42_run box5188_11_gram42_left_eq box5188_11_gram42_right_eq box5188_11_gram43_checked box5188_11_gram44_checked

private def box5188_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram41_right.bind (run row5188Orientation.signs 3 0x603232414295))).map Grid.toRows)
private def box5188_11_gram45_run0 : Option (Grid 12) := box5188_11_gram45_run0Rows.map Grid.ofRows
private theorem box5188_11_gram45_run0_eq : (box5188_11_gram41_right.bind (run row5188Orientation.signs 3 0x603232414295)) = box5188_11_gram45_run0 := by decide +kernel

private theorem box5188_11_gram45_run : box5188_11_gram41_right.bind (run row5188Orientation.signs 3 0x603232414295) = box5188_11_gram45_run0 :=
  box5188_11_gram45_run0_eq

def box5188_11_gram45 : Tree 12 := .close 3 0x603232414295
private theorem box5188_11_gram45_checked : box5188_11_gram45.checkToFrom row5188Orientation.signs (fun _ => false) box5188_11_gram41_right = true :=
  Tree.checkToFrom_close_eq box5188_11_gram45_run (by decide +kernel)

def box5188_11_gram41 : Tree 12 := .split 0 0x0 2 9 (159830800097917) box5188_11_gram42 box5188_11_gram45
private theorem box5188_11_gram41_checked : box5188_11_gram41.checkToFrom row5188Orientation.signs (fun _ => false) box5188_11_gram40_left = true :=
  Tree.checkToFrom_split_eq box5188_11_gram41_run box5188_11_gram41_left_eq box5188_11_gram41_right_eq box5188_11_gram42_checked box5188_11_gram45_checked

private def box5188_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram40_right.bind (run row5188Orientation.signs 1 0x4210))).map Grid.toRows)
private def box5188_11_gram46_run0 : Option (Grid 12) := box5188_11_gram46_run0Rows.map Grid.ofRows
private theorem box5188_11_gram46_run0_eq : (box5188_11_gram40_right.bind (run row5188Orientation.signs 1 0x4210)) = box5188_11_gram46_run0 := by decide +kernel

private theorem box5188_11_gram46_run : box5188_11_gram40_right.bind (run row5188Orientation.signs 1 0x4210) = box5188_11_gram46_run0 :=
  box5188_11_gram46_run0_eq

private def box5188_11_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_11_gram46_run0 0 0 2 9 (159830800097917) false).map Grid.toRows)
private def box5188_11_gram46_left : Option (Grid 12) := box5188_11_gram46_leftRows.map Grid.ofRows
private theorem box5188_11_gram46_left_eq : splitChild? row5188Orientation.signs box5188_11_gram46_run0 0 0 2 9 (159830800097917) false = box5188_11_gram46_left := by decide +kernel

private def box5188_11_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_11_gram46_run0 0 0 2 9 (159830800097917) true).map Grid.toRows)
private def box5188_11_gram46_right : Option (Grid 12) := box5188_11_gram46_rightRows.map Grid.ofRows
private theorem box5188_11_gram46_right_eq : splitChild? row5188Orientation.signs box5188_11_gram46_run0 0 0 2 9 (159830800097917) true = box5188_11_gram46_right := by decide +kernel

private def box5188_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram46_left.bind (run row5188Orientation.signs 1 0x4295))).map Grid.toRows)
private def box5188_11_gram47_run0 : Option (Grid 12) := box5188_11_gram47_run0Rows.map Grid.ofRows
private theorem box5188_11_gram47_run0_eq : (box5188_11_gram46_left.bind (run row5188Orientation.signs 1 0x4295)) = box5188_11_gram47_run0 := by decide +kernel

private theorem box5188_11_gram47_run : box5188_11_gram46_left.bind (run row5188Orientation.signs 1 0x4295) = box5188_11_gram47_run0 :=
  box5188_11_gram47_run0_eq

private def box5188_11_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_11_gram47_run0 0 0 3 9 (-62299212340470) false).map Grid.toRows)
private def box5188_11_gram47_left : Option (Grid 12) := box5188_11_gram47_leftRows.map Grid.ofRows
private theorem box5188_11_gram47_left_eq : splitChild? row5188Orientation.signs box5188_11_gram47_run0 0 0 3 9 (-62299212340470) false = box5188_11_gram47_left := by decide +kernel

private def box5188_11_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_11_gram47_run0 0 0 3 9 (-62299212340470) true).map Grid.toRows)
private def box5188_11_gram47_right : Option (Grid 12) := box5188_11_gram47_rightRows.map Grid.ofRows
private theorem box5188_11_gram47_right_eq : splitChild? row5188Orientation.signs box5188_11_gram47_run0 0 0 3 9 (-62299212340470) true = box5188_11_gram47_right := by decide +kernel

private def box5188_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram47_left.bind (run row5188Orientation.signs 8 0x42104031437171637693962153979132))).map Grid.toRows)
private def box5188_11_gram48_run0 : Option (Grid 12) := box5188_11_gram48_run0Rows.map Grid.ofRows
private theorem box5188_11_gram48_run0_eq : (box5188_11_gram47_left.bind (run row5188Orientation.signs 8 0x42104031437171637693962153979132)) = box5188_11_gram48_run0 := by decide +kernel

private theorem box5188_11_gram48_run : box5188_11_gram47_left.bind (run row5188Orientation.signs 8 0x42104031437171637693962153979132) = box5188_11_gram48_run0 :=
  box5188_11_gram48_run0_eq

private def box5188_11_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_11_gram48_run0 0 0 2 3 (85062988375065) false).map Grid.toRows)
private def box5188_11_gram48_left : Option (Grid 12) := box5188_11_gram48_leftRows.map Grid.ofRows
private theorem box5188_11_gram48_left_eq : splitChild? row5188Orientation.signs box5188_11_gram48_run0 0 0 2 3 (85062988375065) false = box5188_11_gram48_left := by decide +kernel

private def box5188_11_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_11_gram48_run0 0 0 2 3 (85062988375065) true).map Grid.toRows)
private def box5188_11_gram48_right : Option (Grid 12) := box5188_11_gram48_rightRows.map Grid.ofRows
private theorem box5188_11_gram48_right_eq : splitChild? row5188Orientation.signs box5188_11_gram48_run0 0 0 2 3 (85062988375065) true = box5188_11_gram48_right := by decide +kernel

private def box5188_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram48_left.bind (run row5188Orientation.signs 8 0x32412130429554323261432161304210216353626032403143212130))).map Grid.toRows)
private def box5188_11_gram49_run0 : Option (Grid 12) := box5188_11_gram49_run0Rows.map Grid.ofRows
private theorem box5188_11_gram49_run0_eq : (box5188_11_gram48_left.bind (run row5188Orientation.signs 8 0x32412130429554323261432161304210216353626032403143212130)) = box5188_11_gram49_run0 := by decide +kernel

private def box5188_11_gram49_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram49_run0.bind (run row5188Orientation.signs 6 0x324121304295543232614321))).map Grid.toRows)
private def box5188_11_gram49_run8 : Option (Grid 12) := box5188_11_gram49_run8Rows.map Grid.ofRows
private theorem box5188_11_gram49_run8_eq : (box5188_11_gram49_run0.bind (run row5188Orientation.signs 6 0x324121304295543232614321)) = box5188_11_gram49_run8 := by decide +kernel

private theorem box5188_11_gram49_run : box5188_11_gram48_left.bind (run row5188Orientation.signs 14 0x32412130429554323261432161304210216353626032403143212130) = box5188_11_gram49_run8 :=
  run_from_eq row5188Orientation.signs 8 6 0x32412130429554323261432161304210216353626032403143212130 box5188_11_gram49_run0_eq (box5188_11_gram49_run8_eq)

def box5188_11_gram49 : Tree 12 := .close 14 0x32412130429554323261432161304210216353626032403143212130
private theorem box5188_11_gram49_checked : box5188_11_gram49.checkToFrom row5188Orientation.signs (fun _ => false) box5188_11_gram48_left = true :=
  Tree.checkToFrom_close_eq box5188_11_gram49_run (by decide +kernel)

private def box5188_11_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram48_right.bind (run row5188Orientation.signs 2 0x32412130))).map Grid.toRows)
private def box5188_11_gram50_run0 : Option (Grid 12) := box5188_11_gram50_run0Rows.map Grid.ofRows
private theorem box5188_11_gram50_run0_eq : (box5188_11_gram48_right.bind (run row5188Orientation.signs 2 0x32412130)) = box5188_11_gram50_run0 := by decide +kernel

private theorem box5188_11_gram50_run : box5188_11_gram48_right.bind (run row5188Orientation.signs 2 0x32412130) = box5188_11_gram50_run0 :=
  box5188_11_gram50_run0_eq

def box5188_11_gram50 : Tree 12 := .close 2 0x32412130
private theorem box5188_11_gram50_checked : box5188_11_gram50.checkToFrom row5188Orientation.signs (fun _ => false) box5188_11_gram48_right = true :=
  Tree.checkToFrom_close_eq box5188_11_gram50_run (by decide +kernel)

def box5188_11_gram48 : Tree 12 := .split 8 0x42104031437171637693962153979132 2 3 (85062988375065) box5188_11_gram49 box5188_11_gram50
private theorem box5188_11_gram48_checked : box5188_11_gram48.checkToFrom row5188Orientation.signs (fun _ => false) box5188_11_gram47_left = true :=
  Tree.checkToFrom_split_eq box5188_11_gram48_run box5188_11_gram48_left_eq box5188_11_gram48_right_eq box5188_11_gram49_checked box5188_11_gram50_checked

private def box5188_11_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram47_right.bind (run row5188Orientation.signs 1 0x5397))).map Grid.toRows)
private def box5188_11_gram51_run0 : Option (Grid 12) := box5188_11_gram51_run0Rows.map Grid.ofRows
private theorem box5188_11_gram51_run0_eq : (box5188_11_gram47_right.bind (run row5188Orientation.signs 1 0x5397)) = box5188_11_gram51_run0 := by decide +kernel

private theorem box5188_11_gram51_run : box5188_11_gram47_right.bind (run row5188Orientation.signs 1 0x5397) = box5188_11_gram51_run0 :=
  box5188_11_gram51_run0_eq

private def box5188_11_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_11_gram51_run0 0 0 2 3 (85062988375065) false).map Grid.toRows)
private def box5188_11_gram51_left : Option (Grid 12) := box5188_11_gram51_leftRows.map Grid.ofRows
private theorem box5188_11_gram51_left_eq : splitChild? row5188Orientation.signs box5188_11_gram51_run0 0 0 2 3 (85062988375065) false = box5188_11_gram51_left := by decide +kernel

private def box5188_11_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5188Orientation.signs box5188_11_gram51_run0 0 0 2 3 (85062988375065) true).map Grid.toRows)
private def box5188_11_gram51_right : Option (Grid 12) := box5188_11_gram51_rightRows.map Grid.ofRows
private theorem box5188_11_gram51_right_eq : splitChild? row5188Orientation.signs box5188_11_gram51_run0 0 0 2 3 (85062988375065) true = box5188_11_gram51_right := by decide +kernel

private def box5188_11_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram51_left.bind (run row5188Orientation.signs 8 0x10434372407274324031432142707240421072957593216353925362326140314321402172302130))).map Grid.toRows)
private def box5188_11_gram52_run0 : Option (Grid 12) := box5188_11_gram52_run0Rows.map Grid.ofRows
private theorem box5188_11_gram52_run0_eq : (box5188_11_gram51_left.bind (run row5188Orientation.signs 8 0x10434372407274324031432142707240421072957593216353925362326140314321402172302130)) = box5188_11_gram52_run0 := by decide +kernel

private def box5188_11_gram52_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram52_run0.bind (run row5188Orientation.signs 8 0x104343724072743240314321427072404210729575932163))).map Grid.toRows)
private def box5188_11_gram52_run8 : Option (Grid 12) := box5188_11_gram52_run8Rows.map Grid.ofRows
private theorem box5188_11_gram52_run8_eq : (box5188_11_gram52_run0.bind (run row5188Orientation.signs 8 0x104343724072743240314321427072404210729575932163)) = box5188_11_gram52_run8 := by decide +kernel

private def box5188_11_gram52_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram52_run8.bind (run row5188Orientation.signs 4 0x1043437240727432))).map Grid.toRows)
private def box5188_11_gram52_run16 : Option (Grid 12) := box5188_11_gram52_run16Rows.map Grid.ofRows
private theorem box5188_11_gram52_run16_eq : (box5188_11_gram52_run8.bind (run row5188Orientation.signs 4 0x1043437240727432)) = box5188_11_gram52_run16 := by decide +kernel

private theorem box5188_11_gram52_run : box5188_11_gram51_left.bind (run row5188Orientation.signs 20 0x10434372407274324031432142707240421072957593216353925362326140314321402172302130) = box5188_11_gram52_run16 :=
  run_from_eq row5188Orientation.signs 8 12 0x10434372407274324031432142707240421072957593216353925362326140314321402172302130 box5188_11_gram52_run0_eq (run_from_eq row5188Orientation.signs 8 4 0x104343724072743240314321427072404210729575932163 box5188_11_gram52_run8_eq (box5188_11_gram52_run16_eq))

def box5188_11_gram52 : Tree 12 := .close 20 0x10434372407274324031432142707240421072957593216353925362326140314321402172302130
private theorem box5188_11_gram52_checked : box5188_11_gram52.checkToFrom row5188Orientation.signs (fun _ => false) box5188_11_gram51_left = true :=
  Tree.checkToFrom_close_eq box5188_11_gram52_run (by decide +kernel)

private def box5188_11_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram51_right.bind (run row5188Orientation.signs 2 0x32412130))).map Grid.toRows)
private def box5188_11_gram53_run0 : Option (Grid 12) := box5188_11_gram53_run0Rows.map Grid.ofRows
private theorem box5188_11_gram53_run0_eq : (box5188_11_gram51_right.bind (run row5188Orientation.signs 2 0x32412130)) = box5188_11_gram53_run0 := by decide +kernel

private theorem box5188_11_gram53_run : box5188_11_gram51_right.bind (run row5188Orientation.signs 2 0x32412130) = box5188_11_gram53_run0 :=
  box5188_11_gram53_run0_eq

def box5188_11_gram53 : Tree 12 := .close 2 0x32412130
private theorem box5188_11_gram53_checked : box5188_11_gram53.checkToFrom row5188Orientation.signs (fun _ => false) box5188_11_gram51_right = true :=
  Tree.checkToFrom_close_eq box5188_11_gram53_run (by decide +kernel)

def box5188_11_gram51 : Tree 12 := .split 1 0x5397 2 3 (85062988375065) box5188_11_gram52 box5188_11_gram53
private theorem box5188_11_gram51_checked : box5188_11_gram51.checkToFrom row5188Orientation.signs (fun _ => false) box5188_11_gram47_right = true :=
  Tree.checkToFrom_split_eq box5188_11_gram51_run box5188_11_gram51_left_eq box5188_11_gram51_right_eq box5188_11_gram52_checked box5188_11_gram53_checked

def box5188_11_gram47 : Tree 12 := .split 1 0x4295 3 9 (-62299212340470) box5188_11_gram48 box5188_11_gram51
private theorem box5188_11_gram47_checked : box5188_11_gram47.checkToFrom row5188Orientation.signs (fun _ => false) box5188_11_gram46_left = true :=
  Tree.checkToFrom_split_eq box5188_11_gram47_run box5188_11_gram47_left_eq box5188_11_gram47_right_eq box5188_11_gram48_checked box5188_11_gram51_checked

private def box5188_11_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5188_11_gram46_right.bind (run row5188Orientation.signs 3 0x603232414295))).map Grid.toRows)
private def box5188_11_gram54_run0 : Option (Grid 12) := box5188_11_gram54_run0Rows.map Grid.ofRows
private theorem box5188_11_gram54_run0_eq : (box5188_11_gram46_right.bind (run row5188Orientation.signs 3 0x603232414295)) = box5188_11_gram54_run0 := by decide +kernel

private theorem box5188_11_gram54_run : box5188_11_gram46_right.bind (run row5188Orientation.signs 3 0x603232414295) = box5188_11_gram54_run0 :=
  box5188_11_gram54_run0_eq

def box5188_11_gram54 : Tree 12 := .close 3 0x603232414295
private theorem box5188_11_gram54_checked : box5188_11_gram54.checkToFrom row5188Orientation.signs (fun _ => false) box5188_11_gram46_right = true :=
  Tree.checkToFrom_close_eq box5188_11_gram54_run (by decide +kernel)

def box5188_11_gram46 : Tree 12 := .split 1 0x4210 2 9 (159830800097917) box5188_11_gram47 box5188_11_gram54
private theorem box5188_11_gram46_checked : box5188_11_gram46.checkToFrom row5188Orientation.signs (fun _ => false) box5188_11_gram40_right = true :=
  Tree.checkToFrom_split_eq box5188_11_gram46_run box5188_11_gram46_left_eq box5188_11_gram46_right_eq box5188_11_gram47_checked box5188_11_gram54_checked

def box5188_11_gram40 : Tree 12 := .split 17 0x21303210326121303210326121303210326121303210326121303210326121303210 3 9 (-99102454275842) box5188_11_gram41 box5188_11_gram46
theorem box5188_11_gram40_checked : box5188_11_gram40.checkToFrom row5188Orientation.signs (fun _ => false) box5188_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box5188_11_gram40_run box5188_11_gram40_left_eq box5188_11_gram40_right_eq box5188_11_gram41_checked box5188_11_gram46_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
