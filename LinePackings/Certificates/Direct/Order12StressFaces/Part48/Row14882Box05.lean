module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part48.Row14882Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part48.Row14882Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14882 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box14882_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14882Pattern row14882Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box14882_5_start : Option (Grid 12) := box14882_5_startRows.map Grid.ofRows
private theorem box14882_5_start_eq : (some (angleStart row14882Pattern row14882Cuts (205635062673177, 206004498580110))) = box14882_5_start := by decide +kernel

private def box14882_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_5_start.bind (run row14882Orientation.signs 3 0xa8979286b973))).map Grid.toRows)
private def box14882_5_gram0_run0 : Option (Grid 12) := box14882_5_gram0_run0Rows.map Grid.ofRows
private theorem box14882_5_gram0_run0_eq : (box14882_5_start.bind (run row14882Orientation.signs 3 0xa8979286b973)) = box14882_5_gram0_run0 := by decide +kernel

private theorem box14882_5_gram0_run : box14882_5_start.bind (run row14882Orientation.signs 3 0xa8979286b973) = box14882_5_gram0_run0 :=
  box14882_5_gram0_run0_eq

private def box14882_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_5_gram0_run0 0 0 2 7 (112494026408898) false).map Grid.toRows)
private def box14882_5_gram0_left : Option (Grid 12) := box14882_5_gram0_leftRows.map Grid.ofRows
private theorem box14882_5_gram0_left_eq : splitChild? row14882Orientation.signs box14882_5_gram0_run0 0 0 2 7 (112494026408898) false = box14882_5_gram0_left := by decide +kernel

private def box14882_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_5_gram0_run0 0 0 2 7 (112494026408898) true).map Grid.toRows)
private def box14882_5_gram0_right : Option (Grid 12) := box14882_5_gram0_rightRows.map Grid.ofRows
private theorem box14882_5_gram0_right_eq : splitChild? row14882Orientation.signs box14882_5_gram0_run0 0 0 2 7 (112494026408898) true = box14882_5_gram0_right := by decide +kernel

private theorem box14882_5_gram1_run : box14882_5_gram0_left.bind (run row14882Orientation.signs 0 0x0) = box14882_5_gram0_left :=
  run_from_zero row14882Orientation.signs 0 box14882_5_gram0_left

private def box14882_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_5_gram0_left 0 0 2 3 (85077629732278) false).map Grid.toRows)
private def box14882_5_gram1_left : Option (Grid 12) := box14882_5_gram1_leftRows.map Grid.ofRows
private theorem box14882_5_gram1_left_eq : splitChild? row14882Orientation.signs box14882_5_gram0_left 0 0 2 3 (85077629732278) false = box14882_5_gram1_left := by decide +kernel

private def box14882_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_5_gram0_left 0 0 2 3 (85077629732278) true).map Grid.toRows)
private def box14882_5_gram1_right : Option (Grid 12) := box14882_5_gram1_rightRows.map Grid.ofRows
private theorem box14882_5_gram1_right_eq : splitChild? row14882Orientation.signs box14882_5_gram0_left 0 0 2 3 (85077629732278) true = box14882_5_gram1_right := by decide +kernel

private def box14882_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_5_gram1_left.bind (run row14882Orientation.signs 4 0x6582612092712130))).map Grid.toRows)
private def box14882_5_gram2_run0 : Option (Grid 12) := box14882_5_gram2_run0Rows.map Grid.ofRows
private theorem box14882_5_gram2_run0_eq : (box14882_5_gram1_left.bind (run row14882Orientation.signs 4 0x6582612092712130)) = box14882_5_gram2_run0 := by decide +kernel

private theorem box14882_5_gram2_run : box14882_5_gram1_left.bind (run row14882Orientation.signs 4 0x6582612092712130) = box14882_5_gram2_run0 :=
  box14882_5_gram2_run0_eq

private def box14882_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_5_gram2_run0 0 0 2 7 (65738790323292) false).map Grid.toRows)
private def box14882_5_gram2_left : Option (Grid 12) := box14882_5_gram2_leftRows.map Grid.ofRows
private theorem box14882_5_gram2_left_eq : splitChild? row14882Orientation.signs box14882_5_gram2_run0 0 0 2 7 (65738790323292) false = box14882_5_gram2_left := by decide +kernel

private def box14882_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_5_gram2_run0 0 0 2 7 (65738790323292) true).map Grid.toRows)
private def box14882_5_gram2_right : Option (Grid 12) := box14882_5_gram2_rightRows.map Grid.ofRows
private theorem box14882_5_gram2_right_eq : splitChild? row14882Orientation.signs box14882_5_gram2_run0 0 0 2 7 (65738790323292) true = box14882_5_gram2_right := by decide +kernel

private theorem box14882_5_gram3_run : box14882_5_gram2_left.bind (run row14882Orientation.signs 0 0x0) = box14882_5_gram2_left :=
  run_from_zero row14882Orientation.signs 0 box14882_5_gram2_left

private def box14882_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_5_gram2_left 0 0 2 3 (52030591984982) false).map Grid.toRows)
private def box14882_5_gram3_left : Option (Grid 12) := box14882_5_gram3_leftRows.map Grid.ofRows
private theorem box14882_5_gram3_left_eq : splitChild? row14882Orientation.signs box14882_5_gram2_left 0 0 2 3 (52030591984982) false = box14882_5_gram3_left := by decide +kernel

private def box14882_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_5_gram2_left 0 0 2 3 (52030591984982) true).map Grid.toRows)
private def box14882_5_gram3_right : Option (Grid 12) := box14882_5_gram3_rightRows.map Grid.ofRows
private theorem box14882_5_gram3_right_eq : splitChild? row14882Orientation.signs box14882_5_gram2_left 0 0 2 3 (52030591984982) true = box14882_5_gram3_right := by decide +kernel

private def box14882_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_5_gram3_left.bind (run row14882Orientation.signs 11 0xb83282656582b3728265b2536582b37282658273b253))).map Grid.toRows)
private def box14882_5_gram4_run0 : Option (Grid 12) := box14882_5_gram4_run0Rows.map Grid.ofRows
private theorem box14882_5_gram4_run0_eq : (box14882_5_gram3_left.bind (run row14882Orientation.signs 11 0xb83282656582b3728265b2536582b37282658273b253)) = box14882_5_gram4_run0 := by decide +kernel

private theorem box14882_5_gram4_run : box14882_5_gram3_left.bind (run row14882Orientation.signs 11 0xb83282656582b3728265b2536582b37282658273b253) = box14882_5_gram4_run0 :=
  box14882_5_gram4_run0_eq

private def box14882_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_5_gram4_run0 0 0 2 7 (42361172280489) false).map Grid.toRows)
private def box14882_5_gram4_left : Option (Grid 12) := box14882_5_gram4_leftRows.map Grid.ofRows
private theorem box14882_5_gram4_left_eq : splitChild? row14882Orientation.signs box14882_5_gram4_run0 0 0 2 7 (42361172280489) false = box14882_5_gram4_left := by decide +kernel

private def box14882_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_5_gram4_run0 0 0 2 7 (42361172280489) true).map Grid.toRows)
private def box14882_5_gram4_right : Option (Grid 12) := box14882_5_gram4_rightRows.map Grid.ofRows
private theorem box14882_5_gram4_right_eq : splitChild? row14882Orientation.signs box14882_5_gram4_run0 0 0 2 7 (42361172280489) true = box14882_5_gram4_right := by decide +kernel

private def box14882_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_5_gram4_left.bind (run row14882Orientation.signs 6 0x312032989287218792738273))).map Grid.toRows)
private def box14882_5_gram5_run0 : Option (Grid 12) := box14882_5_gram5_run0Rows.map Grid.ofRows
private theorem box14882_5_gram5_run0_eq : (box14882_5_gram4_left.bind (run row14882Orientation.signs 6 0x312032989287218792738273)) = box14882_5_gram5_run0 := by decide +kernel

private theorem box14882_5_gram5_run : box14882_5_gram4_left.bind (run row14882Orientation.signs 6 0x312032989287218792738273) = box14882_5_gram5_run0 :=
  box14882_5_gram5_run0_eq

def box14882_5_gram5 : Tree 12 := .close 6 0x312032989287218792738273
private theorem box14882_5_gram5_checked : box14882_5_gram5.checkToFrom row14882Orientation.signs (fun _ => false) box14882_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box14882_5_gram5_run (by decide +kernel)

private def box14882_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_5_gram4_right.bind (run row14882Orientation.signs 11 0xb872b285b897a2868265b97265329273827363727032))).map Grid.toRows)
private def box14882_5_gram6_run0 : Option (Grid 12) := box14882_5_gram6_run0Rows.map Grid.ofRows
private theorem box14882_5_gram6_run0_eq : (box14882_5_gram4_right.bind (run row14882Orientation.signs 11 0xb872b285b897a2868265b97265329273827363727032)) = box14882_5_gram6_run0 := by decide +kernel

private theorem box14882_5_gram6_run : box14882_5_gram4_right.bind (run row14882Orientation.signs 11 0xb872b285b897a2868265b97265329273827363727032) = box14882_5_gram6_run0 :=
  box14882_5_gram6_run0_eq

private def box14882_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_5_gram6_run0 0 0 2 3 (35507073111334) false).map Grid.toRows)
private def box14882_5_gram6_left : Option (Grid 12) := box14882_5_gram6_leftRows.map Grid.ofRows
private theorem box14882_5_gram6_left_eq : splitChild? row14882Orientation.signs box14882_5_gram6_run0 0 0 2 3 (35507073111334) false = box14882_5_gram6_left := by decide +kernel

private def box14882_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_5_gram6_run0 0 0 2 3 (35507073111334) true).map Grid.toRows)
private def box14882_5_gram6_right : Option (Grid 12) := box14882_5_gram6_rightRows.map Grid.ofRows
private theorem box14882_5_gram6_right_eq : splitChild? row14882Orientation.signs box14882_5_gram6_run0 0 0 2 3 (35507073111334) true = box14882_5_gram6_right := by decide +kernel

private def box14882_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_5_gram6_left.bind (run row14882Orientation.signs 24 0x72a1a7616180a786a1b47283ba926082b9728652b132b387b187b28582659283827380736172b8326532713270322130))).map Grid.toRows)
private def box14882_5_gram7_run0 : Option (Grid 12) := box14882_5_gram7_run0Rows.map Grid.ofRows
private theorem box14882_5_gram7_run0_eq : (box14882_5_gram6_left.bind (run row14882Orientation.signs 24 0x72a1a7616180a786a1b47283ba926082b9728652b132b387b187b28582659283827380736172b8326532713270322130)) = box14882_5_gram7_run0 := by decide +kernel

private theorem box14882_5_gram7_run : box14882_5_gram6_left.bind (run row14882Orientation.signs 24 0x72a1a7616180a786a1b47283ba926082b9728652b132b387b187b28582659283827380736172b8326532713270322130) = box14882_5_gram7_run0 :=
  box14882_5_gram7_run0_eq

def box14882_5_gram7 : Tree 12 := .close 24 0x72a1a7616180a786a1b47283ba926082b9728652b132b387b187b28582659283827380736172b8326532713270322130
private theorem box14882_5_gram7_checked : box14882_5_gram7.checkToFrom row14882Orientation.signs (fun _ => false) box14882_5_gram6_left = true :=
  Tree.checkToFrom_close_eq box14882_5_gram7_run (by decide +kernel)

private def box14882_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_5_gram6_right.bind (run row14882Orientation.signs 19 0xa821a896a296a286a1b4819396839673927382739173ba92b9726372b1727132927172302130))).map Grid.toRows)
private def box14882_5_gram8_run0 : Option (Grid 12) := box14882_5_gram8_run0Rows.map Grid.ofRows
private theorem box14882_5_gram8_run0_eq : (box14882_5_gram6_right.bind (run row14882Orientation.signs 19 0xa821a896a296a286a1b4819396839673927382739173ba92b9726372b1727132927172302130)) = box14882_5_gram8_run0 := by decide +kernel

private theorem box14882_5_gram8_run : box14882_5_gram6_right.bind (run row14882Orientation.signs 19 0xa821a896a296a286a1b4819396839673927382739173ba92b9726372b1727132927172302130) = box14882_5_gram8_run0 :=
  box14882_5_gram8_run0_eq

def box14882_5_gram8 : Tree 12 := .close 19 0xa821a896a296a286a1b4819396839673927382739173ba92b9726372b1727132927172302130
private theorem box14882_5_gram8_checked : box14882_5_gram8.checkToFrom row14882Orientation.signs (fun _ => false) box14882_5_gram6_right = true :=
  Tree.checkToFrom_close_eq box14882_5_gram8_run (by decide +kernel)

def box14882_5_gram6 : Tree 12 := .split 11 0xb872b285b897a2868265b97265329273827363727032 2 3 (35507073111334) box14882_5_gram7 box14882_5_gram8
private theorem box14882_5_gram6_checked : box14882_5_gram6.checkToFrom row14882Orientation.signs (fun _ => false) box14882_5_gram4_right = true :=
  Tree.checkToFrom_split_eq box14882_5_gram6_run box14882_5_gram6_left_eq box14882_5_gram6_right_eq box14882_5_gram7_checked box14882_5_gram8_checked

def box14882_5_gram4 : Tree 12 := .split 11 0xb83282656582b3728265b2536582b37282658273b253 2 7 (42361172280489) box14882_5_gram5 box14882_5_gram6
private theorem box14882_5_gram4_checked : box14882_5_gram4.checkToFrom row14882Orientation.signs (fun _ => false) box14882_5_gram3_left = true :=
  Tree.checkToFrom_split_eq box14882_5_gram4_run box14882_5_gram4_left_eq box14882_5_gram4_right_eq box14882_5_gram5_checked box14882_5_gram6_checked

private def box14882_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_5_gram3_right.bind (run row14882Orientation.signs 1 0x7230))).map Grid.toRows)
private def box14882_5_gram9_run0 : Option (Grid 12) := box14882_5_gram9_run0Rows.map Grid.ofRows
private theorem box14882_5_gram9_run0_eq : (box14882_5_gram3_right.bind (run row14882Orientation.signs 1 0x7230)) = box14882_5_gram9_run0 := by decide +kernel

private theorem box14882_5_gram9_run : box14882_5_gram3_right.bind (run row14882Orientation.signs 1 0x7230) = box14882_5_gram9_run0 :=
  box14882_5_gram9_run0_eq

def box14882_5_gram9 : Tree 12 := .close 1 0x7230
private theorem box14882_5_gram9_checked : box14882_5_gram9.checkToFrom row14882Orientation.signs (fun _ => false) box14882_5_gram3_right = true :=
  Tree.checkToFrom_close_eq box14882_5_gram9_run (by decide +kernel)

def box14882_5_gram3 : Tree 12 := .split 0 0x0 2 3 (52030591984982) box14882_5_gram4 box14882_5_gram9
private theorem box14882_5_gram3_checked : box14882_5_gram3.checkToFrom row14882Orientation.signs (fun _ => false) box14882_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box14882_5_gram3_run box14882_5_gram3_left_eq box14882_5_gram3_right_eq box14882_5_gram4_checked box14882_5_gram9_checked

private theorem box14882_5_gram10_run : box14882_5_gram2_right.bind (run row14882Orientation.signs 0 0x0) = box14882_5_gram2_right :=
  run_from_zero row14882Orientation.signs 0 box14882_5_gram2_right

private def box14882_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_5_gram2_right 0 0 2 3 (52030591984982) false).map Grid.toRows)
private def box14882_5_gram10_left : Option (Grid 12) := box14882_5_gram10_leftRows.map Grid.ofRows
private theorem box14882_5_gram10_left_eq : splitChild? row14882Orientation.signs box14882_5_gram2_right 0 0 2 3 (52030591984982) false = box14882_5_gram10_left := by decide +kernel

private def box14882_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_5_gram2_right 0 0 2 3 (52030591984982) true).map Grid.toRows)
private def box14882_5_gram10_right : Option (Grid 12) := box14882_5_gram10_rightRows.map Grid.ofRows
private theorem box14882_5_gram10_right_eq : splitChild? row14882Orientation.signs box14882_5_gram2_right 0 0 2 3 (52030591984982) true = box14882_5_gram10_right := by decide +kernel

private def box14882_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_5_gram10_left.bind (run row14882Orientation.signs 9 0xb987b8328265653261808273b25363726032))).map Grid.toRows)
private def box14882_5_gram11_run0 : Option (Grid 12) := box14882_5_gram11_run0Rows.map Grid.ofRows
private theorem box14882_5_gram11_run0_eq : (box14882_5_gram10_left.bind (run row14882Orientation.signs 9 0xb987b8328265653261808273b25363726032)) = box14882_5_gram11_run0 := by decide +kernel

private theorem box14882_5_gram11_run : box14882_5_gram10_left.bind (run row14882Orientation.signs 9 0xb987b8328265653261808273b25363726032) = box14882_5_gram11_run0 :=
  box14882_5_gram11_run0_eq

private def box14882_5_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_5_gram11_run0 0 0 2 7 (89116408366095) false).map Grid.toRows)
private def box14882_5_gram11_left : Option (Grid 12) := box14882_5_gram11_leftRows.map Grid.ofRows
private theorem box14882_5_gram11_left_eq : splitChild? row14882Orientation.signs box14882_5_gram11_run0 0 0 2 7 (89116408366095) false = box14882_5_gram11_left := by decide +kernel

private def box14882_5_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_5_gram11_run0 0 0 2 7 (89116408366095) true).map Grid.toRows)
private def box14882_5_gram11_right : Option (Grid 12) := box14882_5_gram11_rightRows.map Grid.ofRows
private theorem box14882_5_gram11_right_eq : splitChild? row14882Orientation.signs box14882_5_gram11_run0 0 0 2 7 (89116408366095) true = box14882_5_gram11_right := by decide +kernel

private def box14882_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_5_gram11_left.bind (run row14882Orientation.signs 5 0xb897b972927363726072))).map Grid.toRows)
private def box14882_5_gram12_run0 : Option (Grid 12) := box14882_5_gram12_run0Rows.map Grid.ofRows
private theorem box14882_5_gram12_run0_eq : (box14882_5_gram11_left.bind (run row14882Orientation.signs 5 0xb897b972927363726072)) = box14882_5_gram12_run0 := by decide +kernel

private theorem box14882_5_gram12_run : box14882_5_gram11_left.bind (run row14882Orientation.signs 5 0xb897b972927363726072) = box14882_5_gram12_run0 :=
  box14882_5_gram12_run0_eq

private def box14882_5_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_5_gram12_run0 0 0 2 3 (35507073111334) false).map Grid.toRows)
private def box14882_5_gram12_left : Option (Grid 12) := box14882_5_gram12_leftRows.map Grid.ofRows
private theorem box14882_5_gram12_left_eq : splitChild? row14882Orientation.signs box14882_5_gram12_run0 0 0 2 3 (35507073111334) false = box14882_5_gram12_left := by decide +kernel

private def box14882_5_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_5_gram12_run0 0 0 2 3 (35507073111334) true).map Grid.toRows)
private def box14882_5_gram12_right : Option (Grid 12) := box14882_5_gram12_rightRows.map Grid.ofRows
private theorem box14882_5_gram12_right_eq : splitChild? row14882Orientation.signs box14882_5_gram12_run0 0 0 2 3 (35507073111334) true = box14882_5_gram12_right := by decide +kernel

private def box14882_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_5_gram12_left.bind (run row14882Orientation.signs 32 0x83a9a362a281a861a1b4a893a193ba92b132a281a861a3658265a1b4b253ba92a892a592a3626532b132a2819587a586958653868265a1b4b253ba92a892b9729672b372865275326532b13261325386a286b28596839573927382736372753265322130))).map Grid.toRows)
private def box14882_5_gram13_run0 : Option (Grid 12) := box14882_5_gram13_run0Rows.map Grid.ofRows
private theorem box14882_5_gram13_run0_eq : (box14882_5_gram12_left.bind (run row14882Orientation.signs 32 0x83a9a362a281a861a1b4a893a193ba92b132a281a861a3658265a1b4b253ba92a892a592a3626532b132a2819587a586958653868265a1b4b253ba92a892b9729672b372865275326532b13261325386a286b28596839573927382736372753265322130)) = box14882_5_gram13_run0 := by decide +kernel

private def box14882_5_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_5_gram13_run0.bind (run row14882Orientation.signs 18 0x83a9a362a281a861a1b4a893a193ba92b132a281a861a3658265a1b4b253ba92a892a592))).map Grid.toRows)
private def box14882_5_gram13_run32 : Option (Grid 12) := box14882_5_gram13_run32Rows.map Grid.ofRows
private theorem box14882_5_gram13_run32_eq : (box14882_5_gram13_run0.bind (run row14882Orientation.signs 18 0x83a9a362a281a861a1b4a893a193ba92b132a281a861a3658265a1b4b253ba92a892a592)) = box14882_5_gram13_run32 := by decide +kernel

private theorem box14882_5_gram13_run : box14882_5_gram12_left.bind (run row14882Orientation.signs 50 0x83a9a362a281a861a1b4a893a193ba92b132a281a861a3658265a1b4b253ba92a892a592a3626532b132a2819587a586958653868265a1b4b253ba92a892b9729672b372865275326532b13261325386a286b28596839573927382736372753265322130) = box14882_5_gram13_run32 :=
  run_from_eq row14882Orientation.signs 32 18 0x83a9a362a281a861a1b4a893a193ba92b132a281a861a3658265a1b4b253ba92a892a592a3626532b132a2819587a586958653868265a1b4b253ba92a892b9729672b372865275326532b13261325386a286b28596839573927382736372753265322130 box14882_5_gram13_run0_eq (box14882_5_gram13_run32_eq)

def box14882_5_gram13 : Tree 12 := .close 50 0x83a9a362a281a861a1b4a893a193ba92b132a281a861a3658265a1b4b253ba92a892a592a3626532b132a2819587a586958653868265a1b4b253ba92a892b9729672b372865275326532b13261325386a286b28596839573927382736372753265322130
private theorem box14882_5_gram13_checked : box14882_5_gram13.checkToFrom row14882Orientation.signs (fun _ => false) box14882_5_gram12_left = true :=
  Tree.checkToFrom_close_eq box14882_5_gram13_run (by decide +kernel)

private def box14882_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_5_gram12_right.bind (run row14882Orientation.signs 25 0xa062a281a081a861a890a1b48193ba92a892b972a062b13260329130a286a086b28592738273907380736372617270322130))).map Grid.toRows)
private def box14882_5_gram14_run0 : Option (Grid 12) := box14882_5_gram14_run0Rows.map Grid.ofRows
private theorem box14882_5_gram14_run0_eq : (box14882_5_gram12_right.bind (run row14882Orientation.signs 25 0xa062a281a081a861a890a1b48193ba92a892b972a062b13260329130a286a086b28592738273907380736372617270322130)) = box14882_5_gram14_run0 := by decide +kernel

private theorem box14882_5_gram14_run : box14882_5_gram12_right.bind (run row14882Orientation.signs 25 0xa062a281a081a861a890a1b48193ba92a892b972a062b13260329130a286a086b28592738273907380736372617270322130) = box14882_5_gram14_run0 :=
  box14882_5_gram14_run0_eq

def box14882_5_gram14 : Tree 12 := .close 25 0xa062a281a081a861a890a1b48193ba92a892b972a062b13260329130a286a086b28592738273907380736372617270322130
private theorem box14882_5_gram14_checked : box14882_5_gram14.checkToFrom row14882Orientation.signs (fun _ => false) box14882_5_gram12_right = true :=
  Tree.checkToFrom_close_eq box14882_5_gram14_run (by decide +kernel)

def box14882_5_gram12 : Tree 12 := .split 5 0xb897b972927363726072 2 3 (35507073111334) box14882_5_gram13 box14882_5_gram14
private theorem box14882_5_gram12_checked : box14882_5_gram12.checkToFrom row14882Orientation.signs (fun _ => false) box14882_5_gram11_left = true :=
  Tree.checkToFrom_split_eq box14882_5_gram12_run box14882_5_gram12_left_eq box14882_5_gram12_right_eq box14882_5_gram13_checked box14882_5_gram14_checked

private def box14882_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_5_gram11_right.bind (run row14882Orientation.signs 5 0xb897b9729273b3726372))).map Grid.toRows)
private def box14882_5_gram15_run0 : Option (Grid 12) := box14882_5_gram15_run0Rows.map Grid.ofRows
private theorem box14882_5_gram15_run0_eq : (box14882_5_gram11_right.bind (run row14882Orientation.signs 5 0xb897b9729273b3726372)) = box14882_5_gram15_run0 := by decide +kernel

private theorem box14882_5_gram15_run : box14882_5_gram11_right.bind (run row14882Orientation.signs 5 0xb897b9729273b3726372) = box14882_5_gram15_run0 :=
  box14882_5_gram15_run0_eq

private def box14882_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_5_gram15_run0 0 0 2 3 (35507073111334) false).map Grid.toRows)
private def box14882_5_gram15_left : Option (Grid 12) := box14882_5_gram15_leftRows.map Grid.ofRows
private theorem box14882_5_gram15_left_eq : splitChild? row14882Orientation.signs box14882_5_gram15_run0 0 0 2 3 (35507073111334) false = box14882_5_gram15_left := by decide +kernel

private def box14882_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_5_gram15_run0 0 0 2 3 (35507073111334) true).map Grid.toRows)
private def box14882_5_gram15_right : Option (Grid 12) := box14882_5_gram15_rightRows.map Grid.ofRows
private theorem box14882_5_gram15_right_eq : splitChild? row14882Orientation.signs box14882_5_gram15_run0 0 0 2 3 (35507073111334) true = box14882_5_gram15_right := by decide +kernel

private def box14882_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_5_gram15_left.bind (run row14882Orientation.signs 25 0xa193a362a281a86186b7a896a1b49683ba92b972b632b132613296b786b7a28692b3b97392738273b253b3726372b6322130))).map Grid.toRows)
private def box14882_5_gram16_run0 : Option (Grid 12) := box14882_5_gram16_run0Rows.map Grid.ofRows
private theorem box14882_5_gram16_run0_eq : (box14882_5_gram15_left.bind (run row14882Orientation.signs 25 0xa193a362a281a86186b7a896a1b49683ba92b972b632b132613296b786b7a28692b3b97392738273b253b3726372b6322130)) = box14882_5_gram16_run0 := by decide +kernel

private theorem box14882_5_gram16_run : box14882_5_gram15_left.bind (run row14882Orientation.signs 25 0xa193a362a281a86186b7a896a1b49683ba92b972b632b132613296b786b7a28692b3b97392738273b253b3726372b6322130) = box14882_5_gram16_run0 :=
  box14882_5_gram16_run0_eq

def box14882_5_gram16 : Tree 12 := .close 25 0xa193a362a281a86186b7a896a1b49683ba92b972b632b132613296b786b7a28692b3b97392738273b253b3726372b6322130
private theorem box14882_5_gram16_checked : box14882_5_gram16.checkToFrom row14882Orientation.signs (fun _ => false) box14882_5_gram15_left = true :=
  Tree.checkToFrom_close_eq box14882_5_gram16_run (by decide +kernel)

private def box14882_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_5_gram15_right.bind (run row14882Orientation.signs 30 0xa762a281a861a721a890a180a1b4a0b4ba92a892a062b032603240b1b097b187a286b285819392738273917380736372b132713261327032b0212130))).map Grid.toRows)
private def box14882_5_gram17_run0 : Option (Grid 12) := box14882_5_gram17_run0Rows.map Grid.ofRows
private theorem box14882_5_gram17_run0_eq : (box14882_5_gram15_right.bind (run row14882Orientation.signs 30 0xa762a281a861a721a890a180a1b4a0b4ba92a892a062b032603240b1b097b187a286b285819392738273917380736372b132713261327032b0212130)) = box14882_5_gram17_run0 := by decide +kernel

private theorem box14882_5_gram17_run : box14882_5_gram15_right.bind (run row14882Orientation.signs 30 0xa762a281a861a721a890a180a1b4a0b4ba92a892a062b032603240b1b097b187a286b285819392738273917380736372b132713261327032b0212130) = box14882_5_gram17_run0 :=
  box14882_5_gram17_run0_eq

def box14882_5_gram17 : Tree 12 := .close 30 0xa762a281a861a721a890a180a1b4a0b4ba92a892a062b032603240b1b097b187a286b285819392738273917380736372b132713261327032b0212130
private theorem box14882_5_gram17_checked : box14882_5_gram17.checkToFrom row14882Orientation.signs (fun _ => false) box14882_5_gram15_right = true :=
  Tree.checkToFrom_close_eq box14882_5_gram17_run (by decide +kernel)

def box14882_5_gram15 : Tree 12 := .split 5 0xb897b9729273b3726372 2 3 (35507073111334) box14882_5_gram16 box14882_5_gram17
private theorem box14882_5_gram15_checked : box14882_5_gram15.checkToFrom row14882Orientation.signs (fun _ => false) box14882_5_gram11_right = true :=
  Tree.checkToFrom_split_eq box14882_5_gram15_run box14882_5_gram15_left_eq box14882_5_gram15_right_eq box14882_5_gram16_checked box14882_5_gram17_checked

def box14882_5_gram11 : Tree 12 := .split 9 0xb987b8328265653261808273b25363726032 2 7 (89116408366095) box14882_5_gram12 box14882_5_gram15
private theorem box14882_5_gram11_checked : box14882_5_gram11.checkToFrom row14882Orientation.signs (fun _ => false) box14882_5_gram10_left = true :=
  Tree.checkToFrom_split_eq box14882_5_gram11_run box14882_5_gram11_left_eq box14882_5_gram11_right_eq box14882_5_gram12_checked box14882_5_gram15_checked

private def box14882_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_5_gram10_right.bind (run row14882Orientation.signs 32 0x81a6a186a1b4a172a762a281ba90a890618071302130b097b187a296a08681939683927382738073a892b972967263726072a06270326032927182713270723091307130a286927382739073b872637260727032827172302130))).map Grid.toRows)
private def box14882_5_gram18_run0 : Option (Grid 12) := box14882_5_gram18_run0Rows.map Grid.ofRows
private theorem box14882_5_gram18_run0_eq : (box14882_5_gram10_right.bind (run row14882Orientation.signs 32 0x81a6a186a1b4a172a762a281ba90a890618071302130b097b187a296a08681939683927382738073a892b972967263726072a06270326032927182713270723091307130a286927382739073b872637260727032827172302130)) = box14882_5_gram18_run0 := by decide +kernel

private def box14882_5_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_5_gram18_run0.bind (run row14882Orientation.signs 13 0x81a6a186a1b4a172a762a281ba90a890618071302130b097b187))).map Grid.toRows)
private def box14882_5_gram18_run32 : Option (Grid 12) := box14882_5_gram18_run32Rows.map Grid.ofRows
private theorem box14882_5_gram18_run32_eq : (box14882_5_gram18_run0.bind (run row14882Orientation.signs 13 0x81a6a186a1b4a172a762a281ba90a890618071302130b097b187)) = box14882_5_gram18_run32 := by decide +kernel

private theorem box14882_5_gram18_run : box14882_5_gram10_right.bind (run row14882Orientation.signs 45 0x81a6a186a1b4a172a762a281ba90a890618071302130b097b187a296a08681939683927382738073a892b972967263726072a06270326032927182713270723091307130a286927382739073b872637260727032827172302130) = box14882_5_gram18_run32 :=
  run_from_eq row14882Orientation.signs 32 13 0x81a6a186a1b4a172a762a281ba90a890618071302130b097b187a296a08681939683927382738073a892b972967263726072a06270326032927182713270723091307130a286927382739073b872637260727032827172302130 box14882_5_gram18_run0_eq (box14882_5_gram18_run32_eq)

def box14882_5_gram18 : Tree 12 := .close 45 0x81a6a186a1b4a172a762a281ba90a890618071302130b097b187a296a08681939683927382738073a892b972967263726072a06270326032927182713270723091307130a286927382739073b872637260727032827172302130
private theorem box14882_5_gram18_checked : box14882_5_gram18.checkToFrom row14882Orientation.signs (fun _ => false) box14882_5_gram10_right = true :=
  Tree.checkToFrom_close_eq box14882_5_gram18_run (by decide +kernel)

def box14882_5_gram10 : Tree 12 := .split 0 0x0 2 3 (52030591984982) box14882_5_gram11 box14882_5_gram18
private theorem box14882_5_gram10_checked : box14882_5_gram10.checkToFrom row14882Orientation.signs (fun _ => false) box14882_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box14882_5_gram10_run box14882_5_gram10_left_eq box14882_5_gram10_right_eq box14882_5_gram11_checked box14882_5_gram18_checked

def box14882_5_gram2 : Tree 12 := .split 4 0x6582612092712130 2 7 (65738790323292) box14882_5_gram3 box14882_5_gram10
private theorem box14882_5_gram2_checked : box14882_5_gram2.checkToFrom row14882Orientation.signs (fun _ => false) box14882_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box14882_5_gram2_run box14882_5_gram2_left_eq box14882_5_gram2_right_eq box14882_5_gram3_checked box14882_5_gram10_checked

private def box14882_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_5_gram1_right.bind (run row14882Orientation.signs 1 0x7230))).map Grid.toRows)
private def box14882_5_gram19_run0 : Option (Grid 12) := box14882_5_gram19_run0Rows.map Grid.ofRows
private theorem box14882_5_gram19_run0_eq : (box14882_5_gram1_right.bind (run row14882Orientation.signs 1 0x7230)) = box14882_5_gram19_run0 := by decide +kernel

private theorem box14882_5_gram19_run : box14882_5_gram1_right.bind (run row14882Orientation.signs 1 0x7230) = box14882_5_gram19_run0 :=
  box14882_5_gram19_run0_eq

def box14882_5_gram19 : Tree 12 := .close 1 0x7230
private theorem box14882_5_gram19_checked : box14882_5_gram19.checkToFrom row14882Orientation.signs (fun _ => false) box14882_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box14882_5_gram19_run (by decide +kernel)

def box14882_5_gram1 : Tree 12 := .split 0 0x0 2 3 (85077629732278) box14882_5_gram2 box14882_5_gram19
private theorem box14882_5_gram1_checked : box14882_5_gram1.checkToFrom row14882Orientation.signs (fun _ => false) box14882_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box14882_5_gram1_run box14882_5_gram1_left_eq box14882_5_gram1_right_eq box14882_5_gram2_checked box14882_5_gram19_checked

private def box14882_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_5_gram0_right.bind (run row14882Orientation.signs 7 0x3210213092b732b7b987a276b872))).map Grid.toRows)
private def box14882_5_gram20_run0 : Option (Grid 12) := box14882_5_gram20_run0Rows.map Grid.ofRows
private theorem box14882_5_gram20_run0_eq : (box14882_5_gram0_right.bind (run row14882Orientation.signs 7 0x3210213092b732b7b987a276b872)) = box14882_5_gram20_run0 := by decide +kernel

private theorem box14882_5_gram20_run : box14882_5_gram0_right.bind (run row14882Orientation.signs 7 0x3210213092b732b7b987a276b872) = box14882_5_gram20_run0 :=
  box14882_5_gram20_run0_eq

private def box14882_5_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_5_gram20_run0 0 0 2 3 (79240225126610) false).map Grid.toRows)
private def box14882_5_gram20_left : Option (Grid 12) := box14882_5_gram20_leftRows.map Grid.ofRows
private theorem box14882_5_gram20_left_eq : splitChild? row14882Orientation.signs box14882_5_gram20_run0 0 0 2 3 (79240225126610) false = box14882_5_gram20_left := by decide +kernel

private def box14882_5_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_5_gram20_run0 0 0 2 3 (79240225126610) true).map Grid.toRows)
private def box14882_5_gram20_right : Option (Grid 12) := box14882_5_gram20_rightRows.map Grid.ofRows
private theorem box14882_5_gram20_right_eq : splitChild? row14882Orientation.signs box14882_5_gram20_run0 0 0 2 3 (79240225126610) true = box14882_5_gram20_right := by decide +kernel

private def box14882_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_5_gram20_left.bind (run row14882Orientation.signs 4 0xb187827392312130))).map Grid.toRows)
private def box14882_5_gram21_run0 : Option (Grid 12) := box14882_5_gram21_run0Rows.map Grid.ofRows
private theorem box14882_5_gram21_run0_eq : (box14882_5_gram20_left.bind (run row14882Orientation.signs 4 0xb187827392312130)) = box14882_5_gram21_run0 := by decide +kernel

private theorem box14882_5_gram21_run : box14882_5_gram20_left.bind (run row14882Orientation.signs 4 0xb187827392312130) = box14882_5_gram21_run0 :=
  box14882_5_gram21_run0_eq

private def box14882_5_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_5_gram21_run0 0 0 2 7 (135765591779230) false).map Grid.toRows)
private def box14882_5_gram21_left : Option (Grid 12) := box14882_5_gram21_leftRows.map Grid.ofRows
private theorem box14882_5_gram21_left_eq : splitChild? row14882Orientation.signs box14882_5_gram21_run0 0 0 2 7 (135765591779230) false = box14882_5_gram21_left := by decide +kernel

private def box14882_5_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_5_gram21_run0 0 0 2 7 (135765591779230) true).map Grid.toRows)
private def box14882_5_gram21_right : Option (Grid 12) := box14882_5_gram21_rightRows.map Grid.ofRows
private theorem box14882_5_gram21_right_eq : splitChild? row14882Orientation.signs box14882_5_gram21_run0 0 0 2 7 (135765591779230) true = box14882_5_gram21_right := by decide +kernel

private def box14882_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_5_gram21_left.bind (run row14882Orientation.signs 32 0xa197a1b4a172a762a271ba90a1b4a762a062a271ba90a1b4a762a062a281ba90a1b4ba92a892a062a281a041a897a1b4ba92a76240b1a281a897a1b4ba92a762a281b097a1b4ba92b972b132b297927360728271b021))).map Grid.toRows)
private def box14882_5_gram22_run0 : Option (Grid 12) := box14882_5_gram22_run0Rows.map Grid.ofRows
private theorem box14882_5_gram22_run0_eq : (box14882_5_gram21_left.bind (run row14882Orientation.signs 32 0xa197a1b4a172a762a271ba90a1b4a762a062a271ba90a1b4a762a062a281ba90a1b4ba92a892a062a281a041a897a1b4ba92a76240b1a281a897a1b4ba92a762a281b097a1b4ba92b972b132b297927360728271b021)) = box14882_5_gram22_run0 := by decide +kernel

private def box14882_5_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_5_gram22_run0.bind (run row14882Orientation.signs 11 0xa197a1b4a172a762a271ba90a1b4a762a062a271ba90))).map Grid.toRows)
private def box14882_5_gram22_run32 : Option (Grid 12) := box14882_5_gram22_run32Rows.map Grid.ofRows
private theorem box14882_5_gram22_run32_eq : (box14882_5_gram22_run0.bind (run row14882Orientation.signs 11 0xa197a1b4a172a762a271ba90a1b4a762a062a271ba90)) = box14882_5_gram22_run32 := by decide +kernel

private theorem box14882_5_gram22_run : box14882_5_gram21_left.bind (run row14882Orientation.signs 43 0xa197a1b4a172a762a271ba90a1b4a762a062a271ba90a1b4a762a062a281ba90a1b4ba92a892a062a281a041a897a1b4ba92a76240b1a281a897a1b4ba92a762a281b097a1b4ba92b972b132b297927360728271b021) = box14882_5_gram22_run32 :=
  run_from_eq row14882Orientation.signs 32 11 0xa197a1b4a172a762a271ba90a1b4a762a062a271ba90a1b4a762a062a281ba90a1b4ba92a892a062a281a041a897a1b4ba92a76240b1a281a897a1b4ba92a762a281b097a1b4ba92b972b132b297927360728271b021 box14882_5_gram22_run0_eq (box14882_5_gram22_run32_eq)

def box14882_5_gram22 : Tree 12 := .close 43 0xa197a1b4a172a762a271ba90a1b4a762a062a271ba90a1b4a762a062a281ba90a1b4ba92a892a062a281a041a897a1b4ba92a76240b1a281a897a1b4ba92a762a281b097a1b4ba92b972b132b297927360728271b021
private theorem box14882_5_gram22_checked : box14882_5_gram22.checkToFrom row14882Orientation.signs (fun _ => false) box14882_5_gram21_left = true :=
  Tree.checkToFrom_close_eq box14882_5_gram22_run (by decide +kernel)

private def box14882_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_5_gram21_right.bind (run row14882Orientation.signs 1 0x32b7))).map Grid.toRows)
private def box14882_5_gram23_run0 : Option (Grid 12) := box14882_5_gram23_run0Rows.map Grid.ofRows
private theorem box14882_5_gram23_run0_eq : (box14882_5_gram21_right.bind (run row14882Orientation.signs 1 0x32b7)) = box14882_5_gram23_run0 := by decide +kernel

private theorem box14882_5_gram23_run : box14882_5_gram21_right.bind (run row14882Orientation.signs 1 0x32b7) = box14882_5_gram23_run0 :=
  box14882_5_gram23_run0_eq

def box14882_5_gram23 : Tree 12 := .close 1 0x32b7
private theorem box14882_5_gram23_checked : box14882_5_gram23.checkToFrom row14882Orientation.signs (fun _ => false) box14882_5_gram21_right = true :=
  Tree.checkToFrom_close_eq box14882_5_gram23_run (by decide +kernel)

def box14882_5_gram21 : Tree 12 := .split 4 0xb187827392312130 2 7 (135765591779230) box14882_5_gram22 box14882_5_gram23
private theorem box14882_5_gram21_checked : box14882_5_gram21.checkToFrom row14882Orientation.signs (fun _ => false) box14882_5_gram20_left = true :=
  Tree.checkToFrom_split_eq box14882_5_gram21_run box14882_5_gram21_left_eq box14882_5_gram21_right_eq box14882_5_gram22_checked box14882_5_gram23_checked

private def box14882_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_5_gram20_right.bind (run row14882Orientation.signs 19 0x21a8a1b4ba92a892b182b972b132823192802130321092b7b297a27672b38273927172302130))).map Grid.toRows)
private def box14882_5_gram24_run0 : Option (Grid 12) := box14882_5_gram24_run0Rows.map Grid.ofRows
private theorem box14882_5_gram24_run0_eq : (box14882_5_gram20_right.bind (run row14882Orientation.signs 19 0x21a8a1b4ba92a892b182b972b132823192802130321092b7b297a27672b38273927172302130)) = box14882_5_gram24_run0 := by decide +kernel

private theorem box14882_5_gram24_run : box14882_5_gram20_right.bind (run row14882Orientation.signs 19 0x21a8a1b4ba92a892b182b972b132823192802130321092b7b297a27672b38273927172302130) = box14882_5_gram24_run0 :=
  box14882_5_gram24_run0_eq

def box14882_5_gram24 : Tree 12 := .close 19 0x21a8a1b4ba92a892b182b972b132823192802130321092b7b297a27672b38273927172302130
private theorem box14882_5_gram24_checked : box14882_5_gram24.checkToFrom row14882Orientation.signs (fun _ => false) box14882_5_gram20_right = true :=
  Tree.checkToFrom_close_eq box14882_5_gram24_run (by decide +kernel)

def box14882_5_gram20 : Tree 12 := .split 7 0x3210213092b732b7b987a276b872 2 3 (79240225126610) box14882_5_gram21 box14882_5_gram24
private theorem box14882_5_gram20_checked : box14882_5_gram20.checkToFrom row14882Orientation.signs (fun _ => false) box14882_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box14882_5_gram20_run box14882_5_gram20_left_eq box14882_5_gram20_right_eq box14882_5_gram21_checked box14882_5_gram24_checked

def box14882_5_gram0 : Tree 12 := .split 3 0xa8979286b973 2 7 (112494026408898) box14882_5_gram1 box14882_5_gram20
private theorem box14882_5_gram0_checked : box14882_5_gram0.checkToFrom row14882Orientation.signs (fun _ => false) box14882_5_start = true :=
  Tree.checkToFrom_split_eq box14882_5_gram0_run box14882_5_gram0_left_eq box14882_5_gram0_right_eq box14882_5_gram1_checked box14882_5_gram20_checked

def box14882_5 : CoherenceTree 12 := .box box14882_5_gram0

theorem box14882_5_checked : box14882_5.withAngles row14882Pattern row14882Orientation.signs row14882Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14882Pattern) (s := row14882Orientation.signs) (cuts := row14882Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box14882_5_gram0)
    box14882_5_start_eq box14882_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
