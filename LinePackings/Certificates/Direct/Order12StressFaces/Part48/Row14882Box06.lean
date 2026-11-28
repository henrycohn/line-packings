module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part48.Row14882Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part48.Row14882Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14882 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box14882_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14882Pattern row14882Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box14882_6_start : Option (Grid 12) := box14882_6_startRows.map Grid.ofRows
private theorem box14882_6_start_eq : (some (angleStart row14882Pattern row14882Cuts (206004498580110, 206373934487043))) = box14882_6_start := by decide +kernel

private def box14882_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_6_start.bind (run row14882Orientation.signs 6 0x21303210928675b35183b973))).map Grid.toRows)
private def box14882_6_gram0_run0 : Option (Grid 12) := box14882_6_gram0_run0Rows.map Grid.ofRows
private theorem box14882_6_gram0_run0_eq : (box14882_6_start.bind (run row14882Orientation.signs 6 0x21303210928675b35183b973)) = box14882_6_gram0_run0 := by decide +kernel

private theorem box14882_6_gram0_run : box14882_6_start.bind (run row14882Orientation.signs 6 0x21303210928675b35183b973) = box14882_6_gram0_run0 :=
  box14882_6_gram0_run0_eq

private def box14882_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_6_gram0_run0 0 0 2 7 (113219021286510) false).map Grid.toRows)
private def box14882_6_gram0_left : Option (Grid 12) := box14882_6_gram0_leftRows.map Grid.ofRows
private theorem box14882_6_gram0_left_eq : splitChild? row14882Orientation.signs box14882_6_gram0_run0 0 0 2 7 (113219021286510) false = box14882_6_gram0_left := by decide +kernel

private def box14882_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_6_gram0_run0 0 0 2 7 (113219021286510) true).map Grid.toRows)
private def box14882_6_gram0_right : Option (Grid 12) := box14882_6_gram0_rightRows.map Grid.ofRows
private theorem box14882_6_gram0_right_eq : splitChild? row14882Orientation.signs box14882_6_gram0_run0 0 0 2 7 (113219021286510) true = box14882_6_gram0_right := by decide +kernel

private def box14882_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_6_gram0_left.bind (run row14882Orientation.signs 2 0xb2979271))).map Grid.toRows)
private def box14882_6_gram1_run0 : Option (Grid 12) := box14882_6_gram1_run0Rows.map Grid.ofRows
private theorem box14882_6_gram1_run0_eq : (box14882_6_gram0_left.bind (run row14882Orientation.signs 2 0xb2979271)) = box14882_6_gram1_run0 := by decide +kernel

private theorem box14882_6_gram1_run : box14882_6_gram0_left.bind (run row14882Orientation.signs 2 0xb2979271) = box14882_6_gram1_run0 :=
  box14882_6_gram1_run0_eq

private def box14882_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_6_gram1_run0 0 0 2 3 (85889271598495) false).map Grid.toRows)
private def box14882_6_gram1_left : Option (Grid 12) := box14882_6_gram1_leftRows.map Grid.ofRows
private theorem box14882_6_gram1_left_eq : splitChild? row14882Orientation.signs box14882_6_gram1_run0 0 0 2 3 (85889271598495) false = box14882_6_gram1_left := by decide +kernel

private def box14882_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_6_gram1_run0 0 0 2 3 (85889271598495) true).map Grid.toRows)
private def box14882_6_gram1_right : Option (Grid 12) := box14882_6_gram1_rightRows.map Grid.ofRows
private theorem box14882_6_gram1_right_eq : splitChild? row14882Orientation.signs box14882_6_gram1_run0 0 0 2 3 (85889271598495) true = box14882_6_gram1_right := by decide +kernel

private def box14882_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_6_gram1_left.bind (run row14882Orientation.signs 3 0x658261202130))).map Grid.toRows)
private def box14882_6_gram2_run0 : Option (Grid 12) := box14882_6_gram2_run0Rows.map Grid.ofRows
private theorem box14882_6_gram2_run0_eq : (box14882_6_gram1_left.bind (run row14882Orientation.signs 3 0x658261202130)) = box14882_6_gram2_run0 := by decide +kernel

private theorem box14882_6_gram2_run : box14882_6_gram1_left.bind (run row14882Orientation.signs 3 0x658261202130) = box14882_6_gram2_run0 :=
  box14882_6_gram2_run0_eq

private def box14882_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_6_gram2_run0 0 0 2 7 (66641564686244) false).map Grid.toRows)
private def box14882_6_gram2_left : Option (Grid 12) := box14882_6_gram2_leftRows.map Grid.ofRows
private theorem box14882_6_gram2_left_eq : splitChild? row14882Orientation.signs box14882_6_gram2_run0 0 0 2 7 (66641564686244) false = box14882_6_gram2_left := by decide +kernel

private def box14882_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_6_gram2_run0 0 0 2 7 (66641564686244) true).map Grid.toRows)
private def box14882_6_gram2_right : Option (Grid 12) := box14882_6_gram2_rightRows.map Grid.ofRows
private theorem box14882_6_gram2_right_eq : splitChild? row14882Orientation.signs box14882_6_gram2_run0 0 0 2 7 (66641564686244) true = box14882_6_gram2_right := by decide +kernel

private theorem box14882_6_gram3_run : box14882_6_gram2_left.bind (run row14882Orientation.signs 0 0x0) = box14882_6_gram2_left :=
  run_from_zero row14882Orientation.signs 0 box14882_6_gram2_left

private def box14882_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_6_gram2_left 0 0 2 3 (52976689842236) false).map Grid.toRows)
private def box14882_6_gram3_left : Option (Grid 12) := box14882_6_gram3_leftRows.map Grid.ofRows
private theorem box14882_6_gram3_left_eq : splitChild? row14882Orientation.signs box14882_6_gram2_left 0 0 2 3 (52976689842236) false = box14882_6_gram3_left := by decide +kernel

private def box14882_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_6_gram2_left 0 0 2 3 (52976689842236) true).map Grid.toRows)
private def box14882_6_gram3_right : Option (Grid 12) := box14882_6_gram3_rightRows.map Grid.ofRows
private theorem box14882_6_gram3_right_eq : splitChild? row14882Orientation.signs box14882_6_gram2_left 0 0 2 3 (52976689842236) true = box14882_6_gram3_right := by decide +kernel

private def box14882_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_6_gram3_left.bind (run row14882Orientation.signs 6 0x82656582865282658273b872))).map Grid.toRows)
private def box14882_6_gram4_run0 : Option (Grid 12) := box14882_6_gram4_run0Rows.map Grid.ofRows
private theorem box14882_6_gram4_run0_eq : (box14882_6_gram3_left.bind (run row14882Orientation.signs 6 0x82656582865282658273b872)) = box14882_6_gram4_run0 := by decide +kernel

private theorem box14882_6_gram4_run : box14882_6_gram3_left.bind (run row14882Orientation.signs 6 0x82656582865282658273b872) = box14882_6_gram4_run0 :=
  box14882_6_gram4_run0_eq

private def box14882_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_6_gram4_run0 0 0 2 7 (43352836386111) false).map Grid.toRows)
private def box14882_6_gram4_left : Option (Grid 12) := box14882_6_gram4_leftRows.map Grid.ofRows
private theorem box14882_6_gram4_left_eq : splitChild? row14882Orientation.signs box14882_6_gram4_run0 0 0 2 7 (43352836386111) false = box14882_6_gram4_left := by decide +kernel

private def box14882_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_6_gram4_run0 0 0 2 7 (43352836386111) true).map Grid.toRows)
private def box14882_6_gram4_right : Option (Grid 12) := box14882_6_gram4_rightRows.map Grid.ofRows
private theorem box14882_6_gram4_right_eq : splitChild? row14882Orientation.signs box14882_6_gram4_run0 0 0 2 7 (43352836386111) true = box14882_6_gram4_right := by decide +kernel

private def box14882_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_6_gram4_left.bind (run row14882Orientation.signs 6 0x312032989287218792738273))).map Grid.toRows)
private def box14882_6_gram5_run0 : Option (Grid 12) := box14882_6_gram5_run0Rows.map Grid.ofRows
private theorem box14882_6_gram5_run0_eq : (box14882_6_gram4_left.bind (run row14882Orientation.signs 6 0x312032989287218792738273)) = box14882_6_gram5_run0 := by decide +kernel

private theorem box14882_6_gram5_run : box14882_6_gram4_left.bind (run row14882Orientation.signs 6 0x312032989287218792738273) = box14882_6_gram5_run0 :=
  box14882_6_gram5_run0_eq

def box14882_6_gram5 : Tree 12 := .close 6 0x312032989287218792738273
private theorem box14882_6_gram5_checked : box14882_6_gram5.checkToFrom row14882Orientation.signs (fun _ => false) box14882_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box14882_6_gram5_run (by decide +kernel)

private def box14882_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_6_gram4_right.bind (run row14882Orientation.signs 16 0xb285b897b972b285b897a2868265b972b832653292738273b253637260727032))).map Grid.toRows)
private def box14882_6_gram6_run0 : Option (Grid 12) := box14882_6_gram6_run0Rows.map Grid.ofRows
private theorem box14882_6_gram6_run0_eq : (box14882_6_gram4_right.bind (run row14882Orientation.signs 16 0xb285b897b972b285b897a2868265b972b832653292738273b253637260727032)) = box14882_6_gram6_run0 := by decide +kernel

private theorem box14882_6_gram6_run : box14882_6_gram4_right.bind (run row14882Orientation.signs 16 0xb285b897b972b285b897a2868265b972b832653292738273b253637260727032) = box14882_6_gram6_run0 :=
  box14882_6_gram6_run0_eq

private def box14882_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_6_gram6_run0 0 0 2 3 (36520398964107) false).map Grid.toRows)
private def box14882_6_gram6_left : Option (Grid 12) := box14882_6_gram6_leftRows.map Grid.ofRows
private theorem box14882_6_gram6_left_eq : splitChild? row14882Orientation.signs box14882_6_gram6_run0 0 0 2 3 (36520398964107) false = box14882_6_gram6_left := by decide +kernel

private def box14882_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_6_gram6_run0 0 0 2 3 (36520398964107) true).map Grid.toRows)
private def box14882_6_gram6_right : Option (Grid 12) := box14882_6_gram6_rightRows.map Grid.ofRows
private theorem box14882_6_gram6_right_eq : splitChild? row14882Orientation.signs box14882_6_gram6_run0 0 0 2 3 (36520398964107) true = box14882_6_gram6_right := by decide +kernel

private def box14882_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_6_gram6_left.bind (run row14882Orientation.signs 22 0xa193a362a271a7616180a786a1b4ba926382b9728652b132b285927382738073b872b3726172b83271322130))).map Grid.toRows)
private def box14882_6_gram7_run0 : Option (Grid 12) := box14882_6_gram7_run0Rows.map Grid.ofRows
private theorem box14882_6_gram7_run0_eq : (box14882_6_gram6_left.bind (run row14882Orientation.signs 22 0xa193a362a271a7616180a786a1b4ba926382b9728652b132b285927382738073b872b3726172b83271322130)) = box14882_6_gram7_run0 := by decide +kernel

private theorem box14882_6_gram7_run : box14882_6_gram6_left.bind (run row14882Orientation.signs 22 0xa193a362a271a7616180a786a1b4ba926382b9728652b132b285927382738073b872b3726172b83271322130) = box14882_6_gram7_run0 :=
  box14882_6_gram7_run0_eq

def box14882_6_gram7 : Tree 12 := .close 22 0xa193a362a271a7616180a786a1b4ba926382b9728652b132b285927382738073b872b3726172b83271322130
private theorem box14882_6_gram7_checked : box14882_6_gram7.checkToFrom row14882Orientation.signs (fun _ => false) box14882_6_gram6_left = true :=
  Tree.checkToFrom_close_eq box14882_6_gram7_run (by decide +kernel)

private def box14882_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_6_gram6_right.bind (run row14882Orientation.signs 18 0xa821a890a896a296a1b4968396739273ba92b9726372b172a06271326032927172302130))).map Grid.toRows)
private def box14882_6_gram8_run0 : Option (Grid 12) := box14882_6_gram8_run0Rows.map Grid.ofRows
private theorem box14882_6_gram8_run0_eq : (box14882_6_gram6_right.bind (run row14882Orientation.signs 18 0xa821a890a896a296a1b4968396739273ba92b9726372b172a06271326032927172302130)) = box14882_6_gram8_run0 := by decide +kernel

private theorem box14882_6_gram8_run : box14882_6_gram6_right.bind (run row14882Orientation.signs 18 0xa821a890a896a296a1b4968396739273ba92b9726372b172a06271326032927172302130) = box14882_6_gram8_run0 :=
  box14882_6_gram8_run0_eq

def box14882_6_gram8 : Tree 12 := .close 18 0xa821a890a896a296a1b4968396739273ba92b9726372b172a06271326032927172302130
private theorem box14882_6_gram8_checked : box14882_6_gram8.checkToFrom row14882Orientation.signs (fun _ => false) box14882_6_gram6_right = true :=
  Tree.checkToFrom_close_eq box14882_6_gram8_run (by decide +kernel)

def box14882_6_gram6 : Tree 12 := .split 16 0xb285b897b972b285b897a2868265b972b832653292738273b253637260727032 2 3 (36520398964107) box14882_6_gram7 box14882_6_gram8
private theorem box14882_6_gram6_checked : box14882_6_gram6.checkToFrom row14882Orientation.signs (fun _ => false) box14882_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box14882_6_gram6_run box14882_6_gram6_left_eq box14882_6_gram6_right_eq box14882_6_gram7_checked box14882_6_gram8_checked

def box14882_6_gram4 : Tree 12 := .split 6 0x82656582865282658273b872 2 7 (43352836386111) box14882_6_gram5 box14882_6_gram6
private theorem box14882_6_gram4_checked : box14882_6_gram4.checkToFrom row14882Orientation.signs (fun _ => false) box14882_6_gram3_left = true :=
  Tree.checkToFrom_split_eq box14882_6_gram4_run box14882_6_gram4_left_eq box14882_6_gram4_right_eq box14882_6_gram5_checked box14882_6_gram6_checked

private def box14882_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_6_gram3_right.bind (run row14882Orientation.signs 1 0x7230))).map Grid.toRows)
private def box14882_6_gram9_run0 : Option (Grid 12) := box14882_6_gram9_run0Rows.map Grid.ofRows
private theorem box14882_6_gram9_run0_eq : (box14882_6_gram3_right.bind (run row14882Orientation.signs 1 0x7230)) = box14882_6_gram9_run0 := by decide +kernel

private theorem box14882_6_gram9_run : box14882_6_gram3_right.bind (run row14882Orientation.signs 1 0x7230) = box14882_6_gram9_run0 :=
  box14882_6_gram9_run0_eq

def box14882_6_gram9 : Tree 12 := .close 1 0x7230
private theorem box14882_6_gram9_checked : box14882_6_gram9.checkToFrom row14882Orientation.signs (fun _ => false) box14882_6_gram3_right = true :=
  Tree.checkToFrom_close_eq box14882_6_gram9_run (by decide +kernel)

def box14882_6_gram3 : Tree 12 := .split 0 0x0 2 3 (52976689842236) box14882_6_gram4 box14882_6_gram9
private theorem box14882_6_gram3_checked : box14882_6_gram3.checkToFrom row14882Orientation.signs (fun _ => false) box14882_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box14882_6_gram3_run box14882_6_gram3_left_eq box14882_6_gram3_right_eq box14882_6_gram4_checked box14882_6_gram9_checked

private theorem box14882_6_gram10_run : box14882_6_gram2_right.bind (run row14882Orientation.signs 0 0x0) = box14882_6_gram2_right :=
  run_from_zero row14882Orientation.signs 0 box14882_6_gram2_right

private def box14882_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_6_gram2_right 0 0 2 3 (52976689842236) false).map Grid.toRows)
private def box14882_6_gram10_left : Option (Grid 12) := box14882_6_gram10_leftRows.map Grid.ofRows
private theorem box14882_6_gram10_left_eq : splitChild? row14882Orientation.signs box14882_6_gram2_right 0 0 2 3 (52976689842236) false = box14882_6_gram10_left := by decide +kernel

private def box14882_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_6_gram2_right 0 0 2 3 (52976689842236) true).map Grid.toRows)
private def box14882_6_gram10_right : Option (Grid 12) := box14882_6_gram10_rightRows.map Grid.ofRows
private theorem box14882_6_gram10_right_eq : splitChild? row14882Orientation.signs box14882_6_gram2_right 0 0 2 3 (52976689842236) true = box14882_6_gram10_right := by decide +kernel

private def box14882_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_6_gram10_left.bind (run row14882Orientation.signs 12 0xb987b897b8328265b9726532618092738273b25363726032))).map Grid.toRows)
private def box14882_6_gram11_run0 : Option (Grid 12) := box14882_6_gram11_run0Rows.map Grid.ofRows
private theorem box14882_6_gram11_run0_eq : (box14882_6_gram10_left.bind (run row14882Orientation.signs 12 0xb987b897b8328265b9726532618092738273b25363726032)) = box14882_6_gram11_run0 := by decide +kernel

private theorem box14882_6_gram11_run : box14882_6_gram10_left.bind (run row14882Orientation.signs 12 0xb987b897b8328265b9726532618092738273b25363726032) = box14882_6_gram11_run0 :=
  box14882_6_gram11_run0_eq

private def box14882_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_6_gram11_run0 0 0 2 7 (89930292986377) false).map Grid.toRows)
private def box14882_6_gram11_left : Option (Grid 12) := box14882_6_gram11_leftRows.map Grid.ofRows
private theorem box14882_6_gram11_left_eq : splitChild? row14882Orientation.signs box14882_6_gram11_run0 0 0 2 7 (89930292986377) false = box14882_6_gram11_left := by decide +kernel

private def box14882_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_6_gram11_run0 0 0 2 7 (89930292986377) true).map Grid.toRows)
private def box14882_6_gram11_right : Option (Grid 12) := box14882_6_gram11_rightRows.map Grid.ofRows
private theorem box14882_6_gram11_right_eq : splitChild? row14882Orientation.signs box14882_6_gram11_run0 0 0 2 7 (89930292986377) true = box14882_6_gram11_right := by decide +kernel

private def box14882_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_6_gram11_left.bind (run row14882Orientation.signs 3 0xb897b9726072))).map Grid.toRows)
private def box14882_6_gram12_run0 : Option (Grid 12) := box14882_6_gram12_run0Rows.map Grid.ofRows
private theorem box14882_6_gram12_run0_eq : (box14882_6_gram11_left.bind (run row14882Orientation.signs 3 0xb897b9726072)) = box14882_6_gram12_run0 := by decide +kernel

private theorem box14882_6_gram12_run : box14882_6_gram11_left.bind (run row14882Orientation.signs 3 0xb897b9726072) = box14882_6_gram12_run0 :=
  box14882_6_gram12_run0_eq

private def box14882_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_6_gram12_run0 0 0 2 3 (36520398964107) false).map Grid.toRows)
private def box14882_6_gram12_left : Option (Grid 12) := box14882_6_gram12_leftRows.map Grid.ofRows
private theorem box14882_6_gram12_left_eq : splitChild? row14882Orientation.signs box14882_6_gram12_run0 0 0 2 3 (36520398964107) false = box14882_6_gram12_left := by decide +kernel

private def box14882_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_6_gram12_run0 0 0 2 3 (36520398964107) true).map Grid.toRows)
private def box14882_6_gram12_right : Option (Grid 12) := box14882_6_gram12_rightRows.map Grid.ofRows
private theorem box14882_6_gram12_right_eq : splitChild? row14882Orientation.signs box14882_6_gram12_run0 0 0 2 3 (36520398964107) true = box14882_6_gram12_right := by decide +kernel

private def box14882_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_6_gram12_left.bind (run row14882Orientation.signs 12 0xb253b8975386a286b972b372865265329273827363722130))).map Grid.toRows)
private def box14882_6_gram13_run0 : Option (Grid 12) := box14882_6_gram13_run0Rows.map Grid.ofRows
private theorem box14882_6_gram13_run0_eq : (box14882_6_gram12_left.bind (run row14882Orientation.signs 12 0xb253b8975386a286b972b372865265329273827363722130)) = box14882_6_gram13_run0 := by decide +kernel

private theorem box14882_6_gram13_run : box14882_6_gram12_left.bind (run row14882Orientation.signs 12 0xb253b8975386a286b972b372865265329273827363722130) = box14882_6_gram13_run0 :=
  box14882_6_gram13_run0_eq

private def box14882_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_6_gram13_run0 0 0 2 7 (78285928836310) false).map Grid.toRows)
private def box14882_6_gram13_left : Option (Grid 12) := box14882_6_gram13_leftRows.map Grid.ofRows
private theorem box14882_6_gram13_left_eq : splitChild? row14882Orientation.signs box14882_6_gram13_run0 0 0 2 7 (78285928836310) false = box14882_6_gram13_left := by decide +kernel

private def box14882_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_6_gram13_run0 0 0 2 7 (78285928836310) true).map Grid.toRows)
private def box14882_6_gram13_right : Option (Grid 12) := box14882_6_gram13_rightRows.map Grid.ofRows
private theorem box14882_6_gram13_right_eq : splitChild? row14882Orientation.signs box14882_6_gram13_run0 0 0 2 7 (78285928836310) true = box14882_6_gram13_right := by decide +kernel

private def box14882_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_6_gram13_left.bind (run row14882Orientation.signs 25 0xb1a4a193ba92b972a362b132a281a86186b7a896a296b285a1b49683967392738273ba92b972b672967263726172b632b132))).map Grid.toRows)
private def box14882_6_gram14_run0 : Option (Grid 12) := box14882_6_gram14_run0Rows.map Grid.ofRows
private theorem box14882_6_gram14_run0_eq : (box14882_6_gram13_left.bind (run row14882Orientation.signs 25 0xb1a4a193ba92b972a362b132a281a86186b7a896a296b285a1b49683967392738273ba92b972b672967263726172b632b132)) = box14882_6_gram14_run0 := by decide +kernel

private theorem box14882_6_gram14_run : box14882_6_gram13_left.bind (run row14882Orientation.signs 25 0xb1a4a193ba92b972a362b132a281a86186b7a896a296b285a1b49683967392738273ba92b972b672967263726172b632b132) = box14882_6_gram14_run0 :=
  box14882_6_gram14_run0_eq

def box14882_6_gram14 : Tree 12 := .close 25 0xb1a4a193ba92b972a362b132a281a86186b7a896a296b285a1b49683967392738273ba92b972b672967263726172b632b132
private theorem box14882_6_gram14_checked : box14882_6_gram14.checkToFrom row14882Orientation.signs (fun _ => false) box14882_6_gram13_left = true :=
  Tree.checkToFrom_close_eq box14882_6_gram14_run (by decide +kernel)

private def box14882_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_6_gram13_right.bind (run row14882Orientation.signs 14 0xb1a4a193ba92b972a362a281a896a296a1b496839273ba926372b132))).map Grid.toRows)
private def box14882_6_gram15_run0 : Option (Grid 12) := box14882_6_gram15_run0Rows.map Grid.ofRows
private theorem box14882_6_gram15_run0_eq : (box14882_6_gram13_right.bind (run row14882Orientation.signs 14 0xb1a4a193ba92b972a362a281a896a296a1b496839273ba926372b132)) = box14882_6_gram15_run0 := by decide +kernel

private theorem box14882_6_gram15_run : box14882_6_gram13_right.bind (run row14882Orientation.signs 14 0xb1a4a193ba92b972a362a281a896a296a1b496839273ba926372b132) = box14882_6_gram15_run0 :=
  box14882_6_gram15_run0_eq

def box14882_6_gram15 : Tree 12 := .close 14 0xb1a4a193ba92b972a362a281a896a296a1b496839273ba926372b132
private theorem box14882_6_gram15_checked : box14882_6_gram15.checkToFrom row14882Orientation.signs (fun _ => false) box14882_6_gram13_right = true :=
  Tree.checkToFrom_close_eq box14882_6_gram15_run (by decide +kernel)

def box14882_6_gram13 : Tree 12 := .split 12 0xb253b8975386a286b972b372865265329273827363722130 2 7 (78285928836310) box14882_6_gram14 box14882_6_gram15
private theorem box14882_6_gram13_checked : box14882_6_gram13.checkToFrom row14882Orientation.signs (fun _ => false) box14882_6_gram12_left = true :=
  Tree.checkToFrom_split_eq box14882_6_gram13_run box14882_6_gram13_left_eq box14882_6_gram13_right_eq box14882_6_gram14_checked box14882_6_gram15_checked

private def box14882_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_6_gram12_right.bind (run row14882Orientation.signs 30 0xa193a362a281a861a890618086b7a1b48193ba92a892b972a062b632b13260329130b187a286a086b285927382739073807363726172713270322130))).map Grid.toRows)
private def box14882_6_gram16_run0 : Option (Grid 12) := box14882_6_gram16_run0Rows.map Grid.ofRows
private theorem box14882_6_gram16_run0_eq : (box14882_6_gram12_right.bind (run row14882Orientation.signs 30 0xa193a362a281a861a890618086b7a1b48193ba92a892b972a062b632b13260329130b187a286a086b285927382739073807363726172713270322130)) = box14882_6_gram16_run0 := by decide +kernel

private theorem box14882_6_gram16_run : box14882_6_gram12_right.bind (run row14882Orientation.signs 30 0xa193a362a281a861a890618086b7a1b48193ba92a892b972a062b632b13260329130b187a286a086b285927382739073807363726172713270322130) = box14882_6_gram16_run0 :=
  box14882_6_gram16_run0_eq

def box14882_6_gram16 : Tree 12 := .close 30 0xa193a362a281a861a890618086b7a1b48193ba92a892b972a062b632b13260329130b187a286a086b285927382739073807363726172713270322130
private theorem box14882_6_gram16_checked : box14882_6_gram16.checkToFrom row14882Orientation.signs (fun _ => false) box14882_6_gram12_right = true :=
  Tree.checkToFrom_close_eq box14882_6_gram16_run (by decide +kernel)

def box14882_6_gram12 : Tree 12 := .split 3 0xb897b9726072 2 3 (36520398964107) box14882_6_gram13 box14882_6_gram16
private theorem box14882_6_gram12_checked : box14882_6_gram12.checkToFrom row14882Orientation.signs (fun _ => false) box14882_6_gram11_left = true :=
  Tree.checkToFrom_split_eq box14882_6_gram12_run box14882_6_gram12_left_eq box14882_6_gram12_right_eq box14882_6_gram13_checked box14882_6_gram16_checked

private def box14882_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_6_gram11_right.bind (run row14882Orientation.signs 4 0xb897b97292736372))).map Grid.toRows)
private def box14882_6_gram17_run0 : Option (Grid 12) := box14882_6_gram17_run0Rows.map Grid.ofRows
private theorem box14882_6_gram17_run0_eq : (box14882_6_gram11_right.bind (run row14882Orientation.signs 4 0xb897b97292736372)) = box14882_6_gram17_run0 := by decide +kernel

private theorem box14882_6_gram17_run : box14882_6_gram11_right.bind (run row14882Orientation.signs 4 0xb897b97292736372) = box14882_6_gram17_run0 :=
  box14882_6_gram17_run0_eq

private def box14882_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_6_gram17_run0 0 0 2 3 (36520398964107) false).map Grid.toRows)
private def box14882_6_gram17_left : Option (Grid 12) := box14882_6_gram17_leftRows.map Grid.ofRows
private theorem box14882_6_gram17_left_eq : splitChild? row14882Orientation.signs box14882_6_gram17_run0 0 0 2 3 (36520398964107) false = box14882_6_gram17_left := by decide +kernel

private def box14882_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_6_gram17_run0 0 0 2 3 (36520398964107) true).map Grid.toRows)
private def box14882_6_gram17_right : Option (Grid 12) := box14882_6_gram17_rightRows.map Grid.ofRows
private theorem box14882_6_gram17_right_eq : splitChild? row14882Orientation.signs box14882_6_gram17_run0 0 0 2 3 (36520398964107) true = box14882_6_gram17_right := by decide +kernel

private def box14882_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_6_gram17_left.bind (run row14882Orientation.signs 23 0xb1a4ba93a193a362a281a861a896a1b49683ba92b972b132613286b7a28692b392738273b253b3726372b6322130))).map Grid.toRows)
private def box14882_6_gram18_run0 : Option (Grid 12) := box14882_6_gram18_run0Rows.map Grid.ofRows
private theorem box14882_6_gram18_run0_eq : (box14882_6_gram17_left.bind (run row14882Orientation.signs 23 0xb1a4ba93a193a362a281a861a896a1b49683ba92b972b132613286b7a28692b392738273b253b3726372b6322130)) = box14882_6_gram18_run0 := by decide +kernel

private theorem box14882_6_gram18_run : box14882_6_gram17_left.bind (run row14882Orientation.signs 23 0xb1a4ba93a193a362a281a861a896a1b49683ba92b972b132613286b7a28692b392738273b253b3726372b6322130) = box14882_6_gram18_run0 :=
  box14882_6_gram18_run0_eq

def box14882_6_gram18 : Tree 12 := .close 23 0xb1a4ba93a193a362a281a861a896a1b49683ba92b972b132613286b7a28692b392738273b253b3726372b6322130
private theorem box14882_6_gram18_checked : box14882_6_gram18.checkToFrom row14882Orientation.signs (fun _ => false) box14882_6_gram17_left = true :=
  Tree.checkToFrom_close_eq box14882_6_gram18_run (by decide +kernel)

private def box14882_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_6_gram17_right.bind (run row14882Orientation.signs 32 0x71a2a762a781a281a861a890a180a896a1b4a0b49683ba92b972a062b1326132b032603240b186b7b097b187a286b2858193927382739173b073907380736372b632b132713270322130))).map Grid.toRows)
private def box14882_6_gram19_run0 : Option (Grid 12) := box14882_6_gram19_run0Rows.map Grid.ofRows
private theorem box14882_6_gram19_run0_eq : (box14882_6_gram17_right.bind (run row14882Orientation.signs 32 0x71a2a762a781a281a861a890a180a896a1b4a0b49683ba92b972a062b1326132b032603240b186b7b097b187a286b2858193927382739173b073907380736372b632b132713270322130)) = box14882_6_gram19_run0 := by decide +kernel

private def box14882_6_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_6_gram19_run0.bind (run row14882Orientation.signs 5 0x71a2a762a781a281a861))).map Grid.toRows)
private def box14882_6_gram19_run32 : Option (Grid 12) := box14882_6_gram19_run32Rows.map Grid.ofRows
private theorem box14882_6_gram19_run32_eq : (box14882_6_gram19_run0.bind (run row14882Orientation.signs 5 0x71a2a762a781a281a861)) = box14882_6_gram19_run32 := by decide +kernel

private theorem box14882_6_gram19_run : box14882_6_gram17_right.bind (run row14882Orientation.signs 37 0x71a2a762a781a281a861a890a180a896a1b4a0b49683ba92b972a062b1326132b032603240b186b7b097b187a286b2858193927382739173b073907380736372b632b132713270322130) = box14882_6_gram19_run32 :=
  run_from_eq row14882Orientation.signs 32 5 0x71a2a762a781a281a861a890a180a896a1b4a0b49683ba92b972a062b1326132b032603240b186b7b097b187a286b2858193927382739173b073907380736372b632b132713270322130 box14882_6_gram19_run0_eq (box14882_6_gram19_run32_eq)

def box14882_6_gram19 : Tree 12 := .close 37 0x71a2a762a781a281a861a890a180a896a1b4a0b49683ba92b972a062b1326132b032603240b186b7b097b187a286b2858193927382739173b073907380736372b632b132713270322130
private theorem box14882_6_gram19_checked : box14882_6_gram19.checkToFrom row14882Orientation.signs (fun _ => false) box14882_6_gram17_right = true :=
  Tree.checkToFrom_close_eq box14882_6_gram19_run (by decide +kernel)

def box14882_6_gram17 : Tree 12 := .split 4 0xb897b97292736372 2 3 (36520398964107) box14882_6_gram18 box14882_6_gram19
private theorem box14882_6_gram17_checked : box14882_6_gram17.checkToFrom row14882Orientation.signs (fun _ => false) box14882_6_gram11_right = true :=
  Tree.checkToFrom_split_eq box14882_6_gram17_run box14882_6_gram17_left_eq box14882_6_gram17_right_eq box14882_6_gram18_checked box14882_6_gram19_checked

def box14882_6_gram11 : Tree 12 := .split 12 0xb987b897b8328265b9726532618092738273b25363726032 2 7 (89930292986377) box14882_6_gram12 box14882_6_gram17
private theorem box14882_6_gram11_checked : box14882_6_gram11.checkToFrom row14882Orientation.signs (fun _ => false) box14882_6_gram10_left = true :=
  Tree.checkToFrom_split_eq box14882_6_gram11_run box14882_6_gram11_left_eq box14882_6_gram11_right_eq box14882_6_gram12_checked box14882_6_gram17_checked

private def box14882_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_6_gram10_right.bind (run row14882Orientation.signs 32 0x107371a2a792a7627032a2819271a861a890a1802130a296a1b4a0b481938273a89296726172a062b03240b19271ba9096803270913071302130b097b187a286a08681939273827390738073b9726072a062b032703260329271827161803270723091307130b897b097b987a2869073b253b972b87263726072703292718271b02172302130))).map Grid.toRows)
private def box14882_6_gram20_run0 : Option (Grid 12) := box14882_6_gram20_run0Rows.map Grid.ofRows
private theorem box14882_6_gram20_run0_eq : (box14882_6_gram10_right.bind (run row14882Orientation.signs 32 0x107371a2a792a7627032a2819271a861a890a1802130a296a1b4a0b481938273a89296726172a062b03240b19271ba9096803270913071302130b097b187a286a08681939273827390738073b9726072a062b032703260329271827161803270723091307130b897b097b987a2869073b253b972b87263726072703292718271b02172302130)) = box14882_6_gram20_run0 := by decide +kernel

private def box14882_6_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_6_gram20_run0.bind (run row14882Orientation.signs 32 0x107371a2a792a7627032a2819271a861a890a1802130a296a1b4a0b481938273a89296726172a062b03240b19271ba9096803270913071302130b097b187a286a08681939273))).map Grid.toRows)
private def box14882_6_gram20_run32 : Option (Grid 12) := box14882_6_gram20_run32Rows.map Grid.ofRows
private theorem box14882_6_gram20_run32_eq : (box14882_6_gram20_run0.bind (run row14882Orientation.signs 32 0x107371a2a792a7627032a2819271a861a890a1802130a296a1b4a0b481938273a89296726172a062b03240b19271ba9096803270913071302130b097b187a286a08681939273)) = box14882_6_gram20_run32 := by decide +kernel

private def box14882_6_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_6_gram20_run32.bind (run row14882Orientation.signs 3 0x107371a2a792))).map Grid.toRows)
private def box14882_6_gram20_run64 : Option (Grid 12) := box14882_6_gram20_run64Rows.map Grid.ofRows
private theorem box14882_6_gram20_run64_eq : (box14882_6_gram20_run32.bind (run row14882Orientation.signs 3 0x107371a2a792)) = box14882_6_gram20_run64 := by decide +kernel

private theorem box14882_6_gram20_run : box14882_6_gram10_right.bind (run row14882Orientation.signs 67 0x107371a2a792a7627032a2819271a861a890a1802130a296a1b4a0b481938273a89296726172a062b03240b19271ba9096803270913071302130b097b187a286a08681939273827390738073b9726072a062b032703260329271827161803270723091307130b897b097b987a2869073b253b972b87263726072703292718271b02172302130) = box14882_6_gram20_run64 :=
  run_from_eq row14882Orientation.signs 32 35 0x107371a2a792a7627032a2819271a861a890a1802130a296a1b4a0b481938273a89296726172a062b03240b19271ba9096803270913071302130b097b187a286a08681939273827390738073b9726072a062b032703260329271827161803270723091307130b897b097b987a2869073b253b972b87263726072703292718271b02172302130 box14882_6_gram20_run0_eq (run_from_eq row14882Orientation.signs 32 3 0x107371a2a792a7627032a2819271a861a890a1802130a296a1b4a0b481938273a89296726172a062b03240b19271ba9096803270913071302130b097b187a286a08681939273 box14882_6_gram20_run32_eq (box14882_6_gram20_run64_eq))

def box14882_6_gram20 : Tree 12 := .close 67 0x107371a2a792a7627032a2819271a861a890a1802130a296a1b4a0b481938273a89296726172a062b03240b19271ba9096803270913071302130b097b187a286a08681939273827390738073b9726072a062b032703260329271827161803270723091307130b897b097b987a2869073b253b972b87263726072703292718271b02172302130
private theorem box14882_6_gram20_checked : box14882_6_gram20.checkToFrom row14882Orientation.signs (fun _ => false) box14882_6_gram10_right = true :=
  Tree.checkToFrom_close_eq box14882_6_gram20_run (by decide +kernel)

def box14882_6_gram10 : Tree 12 := .split 0 0x0 2 3 (52976689842236) box14882_6_gram11 box14882_6_gram20
private theorem box14882_6_gram10_checked : box14882_6_gram10.checkToFrom row14882Orientation.signs (fun _ => false) box14882_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box14882_6_gram10_run box14882_6_gram10_left_eq box14882_6_gram10_right_eq box14882_6_gram11_checked box14882_6_gram20_checked

def box14882_6_gram2 : Tree 12 := .split 3 0x658261202130 2 7 (66641564686244) box14882_6_gram3 box14882_6_gram10
private theorem box14882_6_gram2_checked : box14882_6_gram2.checkToFrom row14882Orientation.signs (fun _ => false) box14882_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box14882_6_gram2_run box14882_6_gram2_left_eq box14882_6_gram2_right_eq box14882_6_gram3_checked box14882_6_gram10_checked

private def box14882_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_6_gram1_right.bind (run row14882Orientation.signs 1 0x7230))).map Grid.toRows)
private def box14882_6_gram21_run0 : Option (Grid 12) := box14882_6_gram21_run0Rows.map Grid.ofRows
private theorem box14882_6_gram21_run0_eq : (box14882_6_gram1_right.bind (run row14882Orientation.signs 1 0x7230)) = box14882_6_gram21_run0 := by decide +kernel

private theorem box14882_6_gram21_run : box14882_6_gram1_right.bind (run row14882Orientation.signs 1 0x7230) = box14882_6_gram21_run0 :=
  box14882_6_gram21_run0_eq

def box14882_6_gram21 : Tree 12 := .close 1 0x7230
private theorem box14882_6_gram21_checked : box14882_6_gram21.checkToFrom row14882Orientation.signs (fun _ => false) box14882_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box14882_6_gram21_run (by decide +kernel)

def box14882_6_gram1 : Tree 12 := .split 2 0xb2979271 2 3 (85889271598495) box14882_6_gram2 box14882_6_gram21
private theorem box14882_6_gram1_checked : box14882_6_gram1.checkToFrom row14882Orientation.signs (fun _ => false) box14882_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box14882_6_gram1_run box14882_6_gram1_left_eq box14882_6_gram1_right_eq box14882_6_gram2_checked box14882_6_gram21_checked

private def box14882_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_6_gram0_right.bind (run row14882Orientation.signs 16 0x518772b35132213032107521213061203210213092b732b7b987b187a276b872))).map Grid.toRows)
private def box14882_6_gram22_run0 : Option (Grid 12) := box14882_6_gram22_run0Rows.map Grid.ofRows
private theorem box14882_6_gram22_run0_eq : (box14882_6_gram0_right.bind (run row14882Orientation.signs 16 0x518772b35132213032107521213061203210213092b732b7b987b187a276b872)) = box14882_6_gram22_run0 := by decide +kernel

private theorem box14882_6_gram22_run : box14882_6_gram0_right.bind (run row14882Orientation.signs 16 0x518772b35132213032107521213061203210213092b732b7b987b187a276b872) = box14882_6_gram22_run0 :=
  box14882_6_gram22_run0_eq

private def box14882_6_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_6_gram22_run0 0 0 2 3 (80238737973871) false).map Grid.toRows)
private def box14882_6_gram22_left : Option (Grid 12) := box14882_6_gram22_leftRows.map Grid.ofRows
private theorem box14882_6_gram22_left_eq : splitChild? row14882Orientation.signs box14882_6_gram22_run0 0 0 2 3 (80238737973871) false = box14882_6_gram22_left := by decide +kernel

private def box14882_6_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_6_gram22_run0 0 0 2 3 (80238737973871) true).map Grid.toRows)
private def box14882_6_gram22_right : Option (Grid 12) := box14882_6_gram22_rightRows.map Grid.ofRows
private theorem box14882_6_gram22_right_eq : splitChild? row14882Orientation.signs box14882_6_gram22_run0 0 0 2 3 (80238737973871) true = box14882_6_gram22_right := by decide +kernel

private def box14882_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_6_gram22_left.bind (run row14882Orientation.signs 3 0x827392312130))).map Grid.toRows)
private def box14882_6_gram23_run0 : Option (Grid 12) := box14882_6_gram23_run0Rows.map Grid.ofRows
private theorem box14882_6_gram23_run0_eq : (box14882_6_gram22_left.bind (run row14882Orientation.signs 3 0x827392312130)) = box14882_6_gram23_run0 := by decide +kernel

private theorem box14882_6_gram23_run : box14882_6_gram22_left.bind (run row14882Orientation.signs 3 0x827392312130) = box14882_6_gram23_run0 :=
  box14882_6_gram23_run0_eq

private def box14882_6_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_6_gram23_run0 0 0 2 7 (135753631529249) false).map Grid.toRows)
private def box14882_6_gram23_left : Option (Grid 12) := box14882_6_gram23_leftRows.map Grid.ofRows
private theorem box14882_6_gram23_left_eq : splitChild? row14882Orientation.signs box14882_6_gram23_run0 0 0 2 7 (135753631529249) false = box14882_6_gram23_left := by decide +kernel

private def box14882_6_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_6_gram23_run0 0 0 2 7 (135753631529249) true).map Grid.toRows)
private def box14882_6_gram23_right : Option (Grid 12) := box14882_6_gram23_rightRows.map Grid.ofRows
private theorem box14882_6_gram23_right_eq : splitChild? row14882Orientation.signs box14882_6_gram23_run0 0 0 2 7 (135753631529249) true = box14882_6_gram23_right := by decide +kernel

private def box14882_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_6_gram23_left.bind (run row14882Orientation.signs 32 0xb1a4ba93a172a762a362a271a397a1b4a762a281ba90b387a1b4ba92a892a062a281a041b897b097a1b4ba92a892b972b13240b1b021b297b097a2869273637260728271))).map Grid.toRows)
private def box14882_6_gram24_run0 : Option (Grid 12) := box14882_6_gram24_run0Rows.map Grid.ofRows
private theorem box14882_6_gram24_run0_eq : (box14882_6_gram23_left.bind (run row14882Orientation.signs 32 0xb1a4ba93a172a762a362a271a397a1b4a762a281ba90b387a1b4ba92a892a062a281a041b897b097a1b4ba92a892b972b13240b1b021b297b097a2869273637260728271)) = box14882_6_gram24_run0 := by decide +kernel

private def box14882_6_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_6_gram24_run0.bind (run row14882Orientation.signs 2 0xb1a4ba93))).map Grid.toRows)
private def box14882_6_gram24_run32 : Option (Grid 12) := box14882_6_gram24_run32Rows.map Grid.ofRows
private theorem box14882_6_gram24_run32_eq : (box14882_6_gram24_run0.bind (run row14882Orientation.signs 2 0xb1a4ba93)) = box14882_6_gram24_run32 := by decide +kernel

private theorem box14882_6_gram24_run : box14882_6_gram23_left.bind (run row14882Orientation.signs 34 0xb1a4ba93a172a762a362a271a397a1b4a762a281ba90b387a1b4ba92a892a062a281a041b897b097a1b4ba92a892b972b13240b1b021b297b097a2869273637260728271) = box14882_6_gram24_run32 :=
  run_from_eq row14882Orientation.signs 32 2 0xb1a4ba93a172a762a362a271a397a1b4a762a281ba90b387a1b4ba92a892a062a281a041b897b097a1b4ba92a892b972b13240b1b021b297b097a2869273637260728271 box14882_6_gram24_run0_eq (box14882_6_gram24_run32_eq)

def box14882_6_gram24 : Tree 12 := .close 34 0xb1a4ba93a172a762a362a271a397a1b4a762a281ba90b387a1b4ba92a892a062a281a041b897b097a1b4ba92a892b972b13240b1b021b297b097a2869273637260728271
private theorem box14882_6_gram24_checked : box14882_6_gram24.checkToFrom row14882Orientation.signs (fun _ => false) box14882_6_gram23_left = true :=
  Tree.checkToFrom_close_eq box14882_6_gram24_run (by decide +kernel)

private def box14882_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_6_gram23_right.bind (run row14882Orientation.signs 1 0x32b7))).map Grid.toRows)
private def box14882_6_gram25_run0 : Option (Grid 12) := box14882_6_gram25_run0Rows.map Grid.ofRows
private theorem box14882_6_gram25_run0_eq : (box14882_6_gram23_right.bind (run row14882Orientation.signs 1 0x32b7)) = box14882_6_gram25_run0 := by decide +kernel

private theorem box14882_6_gram25_run : box14882_6_gram23_right.bind (run row14882Orientation.signs 1 0x32b7) = box14882_6_gram25_run0 :=
  box14882_6_gram25_run0_eq

def box14882_6_gram25 : Tree 12 := .close 1 0x32b7
private theorem box14882_6_gram25_checked : box14882_6_gram25.checkToFrom row14882Orientation.signs (fun _ => false) box14882_6_gram23_right = true :=
  Tree.checkToFrom_close_eq box14882_6_gram25_run (by decide +kernel)

def box14882_6_gram23 : Tree 12 := .split 3 0x827392312130 2 7 (135753631529249) box14882_6_gram24 box14882_6_gram25
private theorem box14882_6_gram23_checked : box14882_6_gram23.checkToFrom row14882Orientation.signs (fun _ => false) box14882_6_gram22_left = true :=
  Tree.checkToFrom_split_eq box14882_6_gram23_run box14882_6_gram23_left_eq box14882_6_gram23_right_eq box14882_6_gram24_checked box14882_6_gram25_checked

private def box14882_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_6_gram22_right.bind (run row14882Orientation.signs 32 0xa165a1b461b4b193a5b291b2ba92b692a1826182b9729672b6326532b1325132823192b032b0b23072302130b320321072b970b9a598539895b792b7b097b987a276b875957365826372b032b27192717521b02172302130))).map Grid.toRows)
private def box14882_6_gram26_run0 : Option (Grid 12) := box14882_6_gram26_run0Rows.map Grid.ofRows
private theorem box14882_6_gram26_run0_eq : (box14882_6_gram22_right.bind (run row14882Orientation.signs 32 0xa165a1b461b4b193a5b291b2ba92b692a1826182b9729672b6326532b1325132823192b032b0b23072302130b320321072b970b9a598539895b792b7b097b987a276b875957365826372b032b27192717521b02172302130)) = box14882_6_gram26_run0 := by decide +kernel

private def box14882_6_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_6_gram26_run0.bind (run row14882Orientation.signs 12 0xa165a1b461b4b193a5b291b2ba92b692a1826182b9729672))).map Grid.toRows)
private def box14882_6_gram26_run32 : Option (Grid 12) := box14882_6_gram26_run32Rows.map Grid.ofRows
private theorem box14882_6_gram26_run32_eq : (box14882_6_gram26_run0.bind (run row14882Orientation.signs 12 0xa165a1b461b4b193a5b291b2ba92b692a1826182b9729672)) = box14882_6_gram26_run32 := by decide +kernel

private theorem box14882_6_gram26_run : box14882_6_gram22_right.bind (run row14882Orientation.signs 44 0xa165a1b461b4b193a5b291b2ba92b692a1826182b9729672b6326532b1325132823192b032b0b23072302130b320321072b970b9a598539895b792b7b097b987a276b875957365826372b032b27192717521b02172302130) = box14882_6_gram26_run32 :=
  run_from_eq row14882Orientation.signs 32 12 0xa165a1b461b4b193a5b291b2ba92b692a1826182b9729672b6326532b1325132823192b032b0b23072302130b320321072b970b9a598539895b792b7b097b987a276b875957365826372b032b27192717521b02172302130 box14882_6_gram26_run0_eq (box14882_6_gram26_run32_eq)

def box14882_6_gram26 : Tree 12 := .close 44 0xa165a1b461b4b193a5b291b2ba92b692a1826182b9729672b6326532b1325132823192b032b0b23072302130b320321072b970b9a598539895b792b7b097b987a276b875957365826372b032b27192717521b02172302130
private theorem box14882_6_gram26_checked : box14882_6_gram26.checkToFrom row14882Orientation.signs (fun _ => false) box14882_6_gram22_right = true :=
  Tree.checkToFrom_close_eq box14882_6_gram26_run (by decide +kernel)

def box14882_6_gram22 : Tree 12 := .split 16 0x518772b35132213032107521213061203210213092b732b7b987b187a276b872 2 3 (80238737973871) box14882_6_gram23 box14882_6_gram26
private theorem box14882_6_gram22_checked : box14882_6_gram22.checkToFrom row14882Orientation.signs (fun _ => false) box14882_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box14882_6_gram22_run box14882_6_gram22_left_eq box14882_6_gram22_right_eq box14882_6_gram23_checked box14882_6_gram26_checked

def box14882_6_gram0 : Tree 12 := .split 6 0x21303210928675b35183b973 2 7 (113219021286510) box14882_6_gram1 box14882_6_gram22
private theorem box14882_6_gram0_checked : box14882_6_gram0.checkToFrom row14882Orientation.signs (fun _ => false) box14882_6_start = true :=
  Tree.checkToFrom_split_eq box14882_6_gram0_run box14882_6_gram0_left_eq box14882_6_gram0_right_eq box14882_6_gram1_checked box14882_6_gram22_checked

def box14882_6 : CoherenceTree 12 := .box box14882_6_gram0

theorem box14882_6_checked : box14882_6.withAngles row14882Pattern row14882Orientation.signs row14882Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14882Pattern) (s := row14882Orientation.signs) (cuts := row14882Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box14882_6_gram0)
    box14882_6_start_eq box14882_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
