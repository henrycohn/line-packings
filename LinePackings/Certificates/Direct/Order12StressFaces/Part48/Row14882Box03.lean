module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part48.Row14882Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part48.Row14882Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14882 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box14882_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14882Pattern row14882Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box14882_3_start : Option (Grid 12) := box14882_3_startRows.map Grid.ofRows
private theorem box14882_3_start_eq : (some (angleStart row14882Pattern row14882Cuts (204896190859312, 205265626766245))) = box14882_3_start := by decide +kernel

private def box14882_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_3_start.bind (run row14882Orientation.signs 4 0x928675b35183b973))).map Grid.toRows)
private def box14882_3_gram0_run0 : Option (Grid 12) := box14882_3_gram0_run0Rows.map Grid.ofRows
private theorem box14882_3_gram0_run0_eq : (box14882_3_start.bind (run row14882Orientation.signs 4 0x928675b35183b973)) = box14882_3_gram0_run0 := by decide +kernel

private theorem box14882_3_gram0_run : box14882_3_start.bind (run row14882Orientation.signs 4 0x928675b35183b973) = box14882_3_gram0_run0 :=
  box14882_3_gram0_run0_eq

private def box14882_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_3_gram0_run0 0 0 2 7 (111046945961443) false).map Grid.toRows)
private def box14882_3_gram0_left : Option (Grid 12) := box14882_3_gram0_leftRows.map Grid.ofRows
private theorem box14882_3_gram0_left_eq : splitChild? row14882Orientation.signs box14882_3_gram0_run0 0 0 2 7 (111046945961443) false = box14882_3_gram0_left := by decide +kernel

private def box14882_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_3_gram0_run0 0 0 2 7 (111046945961443) true).map Grid.toRows)
private def box14882_3_gram0_right : Option (Grid 12) := box14882_3_gram0_rightRows.map Grid.ofRows
private theorem box14882_3_gram0_right_eq : splitChild? row14882Orientation.signs box14882_3_gram0_run0 0 0 2 7 (111046945961443) true = box14882_3_gram0_right := by decide +kernel

private theorem box14882_3_gram1_run : box14882_3_gram0_left.bind (run row14882Orientation.signs 0 0x0) = box14882_3_gram0_left :=
  run_from_zero row14882Orientation.signs 0 box14882_3_gram0_left

private def box14882_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_3_gram0_left 0 0 2 3 (83458714825123) false).map Grid.toRows)
private def box14882_3_gram1_left : Option (Grid 12) := box14882_3_gram1_leftRows.map Grid.ofRows
private theorem box14882_3_gram1_left_eq : splitChild? row14882Orientation.signs box14882_3_gram0_left 0 0 2 3 (83458714825123) false = box14882_3_gram1_left := by decide +kernel

private def box14882_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_3_gram0_left 0 0 2 3 (83458714825123) true).map Grid.toRows)
private def box14882_3_gram1_right : Option (Grid 12) := box14882_3_gram1_rightRows.map Grid.ofRows
private theorem box14882_3_gram1_right_eq : splitChild? row14882Orientation.signs box14882_3_gram0_left 0 0 2 3 (83458714825123) true = box14882_3_gram1_right := by decide +kernel

private def box14882_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_3_gram1_left.bind (run row14882Orientation.signs 4 0x6120658292712130))).map Grid.toRows)
private def box14882_3_gram2_run0 : Option (Grid 12) := box14882_3_gram2_run0Rows.map Grid.ofRows
private theorem box14882_3_gram2_run0_eq : (box14882_3_gram1_left.bind (run row14882Orientation.signs 4 0x6120658292712130)) = box14882_3_gram2_run0 := by decide +kernel

private theorem box14882_3_gram2_run : box14882_3_gram1_left.bind (run row14882Orientation.signs 4 0x6120658292712130) = box14882_3_gram2_run0 :=
  box14882_3_gram2_run0_eq

private def box14882_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_3_gram2_run0 0 0 2 7 (63937605559042) false).map Grid.toRows)
private def box14882_3_gram2_left : Option (Grid 12) := box14882_3_gram2_leftRows.map Grid.ofRows
private theorem box14882_3_gram2_left_eq : splitChild? row14882Orientation.signs box14882_3_gram2_run0 0 0 2 7 (63937605559042) false = box14882_3_gram2_left := by decide +kernel

private def box14882_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_3_gram2_run0 0 0 2 7 (63937605559042) true).map Grid.toRows)
private def box14882_3_gram2_right : Option (Grid 12) := box14882_3_gram2_rightRows.map Grid.ofRows
private theorem box14882_3_gram2_right_eq : splitChild? row14882Orientation.signs box14882_3_gram2_run0 0 0 2 7 (63937605559042) true = box14882_3_gram2_right := by decide +kernel

private theorem box14882_3_gram3_run : box14882_3_gram2_left.bind (run row14882Orientation.signs 0 0x0) = box14882_3_gram2_left :=
  run_from_zero row14882Orientation.signs 0 box14882_3_gram2_left

private def box14882_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_3_gram2_left 0 0 2 3 (50143489990882) false).map Grid.toRows)
private def box14882_3_gram3_left : Option (Grid 12) := box14882_3_gram3_leftRows.map Grid.ofRows
private theorem box14882_3_gram3_left_eq : splitChild? row14882Orientation.signs box14882_3_gram2_left 0 0 2 3 (50143489990882) false = box14882_3_gram3_left := by decide +kernel

private def box14882_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_3_gram2_left 0 0 2 3 (50143489990882) true).map Grid.toRows)
private def box14882_3_gram3_right : Option (Grid 12) := box14882_3_gram3_rightRows.map Grid.ofRows
private theorem box14882_3_gram3_right_eq : splitChild? row14882Orientation.signs box14882_3_gram2_left 0 0 2 3 (50143489990882) true = box14882_3_gram3_right := by decide +kernel

private def box14882_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_3_gram3_left.bind (run row14882Orientation.signs 3 0x8265b2532130))).map Grid.toRows)
private def box14882_3_gram4_run0 : Option (Grid 12) := box14882_3_gram4_run0Rows.map Grid.ofRows
private theorem box14882_3_gram4_run0_eq : (box14882_3_gram3_left.bind (run row14882Orientation.signs 3 0x8265b2532130)) = box14882_3_gram4_run0 := by decide +kernel

private theorem box14882_3_gram4_run : box14882_3_gram3_left.bind (run row14882Orientation.signs 3 0x8265b2532130) = box14882_3_gram4_run0 :=
  box14882_3_gram4_run0_eq

private def box14882_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_3_gram4_run0 0 0 2 7 (40382935357842) false).map Grid.toRows)
private def box14882_3_gram4_left : Option (Grid 12) := box14882_3_gram4_leftRows.map Grid.ofRows
private theorem box14882_3_gram4_left_eq : splitChild? row14882Orientation.signs box14882_3_gram4_run0 0 0 2 7 (40382935357842) false = box14882_3_gram4_left := by decide +kernel

private def box14882_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_3_gram4_run0 0 0 2 7 (40382935357842) true).map Grid.toRows)
private def box14882_3_gram4_right : Option (Grid 12) := box14882_3_gram4_rightRows.map Grid.ofRows
private theorem box14882_3_gram4_right_eq : splitChild? row14882Orientation.signs box14882_3_gram4_run0 0 0 2 7 (40382935357842) true = box14882_3_gram4_right := by decide +kernel

private def box14882_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_3_gram4_left.bind (run row14882Orientation.signs 10 0x3210329892872187826592838273658286528271))).map Grid.toRows)
private def box14882_3_gram5_run0 : Option (Grid 12) := box14882_3_gram5_run0Rows.map Grid.ofRows
private theorem box14882_3_gram5_run0_eq : (box14882_3_gram4_left.bind (run row14882Orientation.signs 10 0x3210329892872187826592838273658286528271)) = box14882_3_gram5_run0 := by decide +kernel

private theorem box14882_3_gram5_run : box14882_3_gram4_left.bind (run row14882Orientation.signs 10 0x3210329892872187826592838273658286528271) = box14882_3_gram5_run0 :=
  box14882_3_gram5_run0_eq

def box14882_3_gram5 : Tree 12 := .close 10 0x3210329892872187826592838273658286528271
private theorem box14882_3_gram5_checked : box14882_3_gram5.checkToFrom row14882Orientation.signs (fun _ => false) box14882_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box14882_3_gram5_run (by decide +kernel)

private def box14882_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_3_gram4_right.bind (run row14882Orientation.signs 11 0x61809287a28682658652653292738273637260727032))).map Grid.toRows)
private def box14882_3_gram6_run0 : Option (Grid 12) := box14882_3_gram6_run0Rows.map Grid.ofRows
private theorem box14882_3_gram6_run0_eq : (box14882_3_gram4_right.bind (run row14882Orientation.signs 11 0x61809287a28682658652653292738273637260727032)) = box14882_3_gram6_run0 := by decide +kernel

private theorem box14882_3_gram6_run : box14882_3_gram4_right.bind (run row14882Orientation.signs 11 0x61809287a28682658652653292738273637260727032) = box14882_3_gram6_run0 :=
  box14882_3_gram6_run0_eq

private def box14882_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_3_gram6_run0 0 0 2 3 (33485877573762) false).map Grid.toRows)
private def box14882_3_gram6_left : Option (Grid 12) := box14882_3_gram6_leftRows.map Grid.ofRows
private theorem box14882_3_gram6_left_eq : splitChild? row14882Orientation.signs box14882_3_gram6_run0 0 0 2 3 (33485877573762) false = box14882_3_gram6_left := by decide +kernel

private def box14882_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_3_gram6_run0 0 0 2 3 (33485877573762) true).map Grid.toRows)
private def box14882_3_gram6_right : Option (Grid 12) := box14882_3_gram6_rightRows.map Grid.ofRows
private theorem box14882_3_gram6_right_eq : splitChild? row14882Orientation.signs box14882_3_gram6_run0 0 0 2 3 (33485877573762) true = box14882_3_gram6_right := by decide +kernel

private def box14882_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_3_gram6_left.bind (run row14882Orientation.signs 15 0x81a6a896a1b49683ba926382b97263728652928372838273b2535382b132))).map Grid.toRows)
private def box14882_3_gram7_run0 : Option (Grid 12) := box14882_3_gram7_run0Rows.map Grid.ofRows
private theorem box14882_3_gram7_run0_eq : (box14882_3_gram6_left.bind (run row14882Orientation.signs 15 0x81a6a896a1b49683ba926382b97263728652928372838273b2535382b132)) = box14882_3_gram7_run0 := by decide +kernel

private theorem box14882_3_gram7_run : box14882_3_gram6_left.bind (run row14882Orientation.signs 15 0x81a6a896a1b49683ba926382b97263728652928372838273b2535382b132) = box14882_3_gram7_run0 :=
  box14882_3_gram7_run0_eq

def box14882_3_gram7 : Tree 12 := .close 15 0x81a6a896a1b49683ba926382b97263728652928372838273b2535382b132
private theorem box14882_3_gram7_checked : box14882_3_gram7.checkToFrom row14882Orientation.signs (fun _ => false) box14882_3_gram6_left = true :=
  Tree.checkToFrom_close_eq box14882_3_gram7_run (by decide +kernel)

private def box14882_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_3_gram6_right.bind (run row14882Orientation.signs 18 0x81a6a896a1b4a193968396739173ba92b9726372b1726172865271329271827172302130))).map Grid.toRows)
private def box14882_3_gram8_run0 : Option (Grid 12) := box14882_3_gram8_run0Rows.map Grid.ofRows
private theorem box14882_3_gram8_run0_eq : (box14882_3_gram6_right.bind (run row14882Orientation.signs 18 0x81a6a896a1b4a193968396739173ba92b9726372b1726172865271329271827172302130)) = box14882_3_gram8_run0 := by decide +kernel

private theorem box14882_3_gram8_run : box14882_3_gram6_right.bind (run row14882Orientation.signs 18 0x81a6a896a1b4a193968396739173ba92b9726372b1726172865271329271827172302130) = box14882_3_gram8_run0 :=
  box14882_3_gram8_run0_eq

def box14882_3_gram8 : Tree 12 := .close 18 0x81a6a896a1b4a193968396739173ba92b9726372b1726172865271329271827172302130
private theorem box14882_3_gram8_checked : box14882_3_gram8.checkToFrom row14882Orientation.signs (fun _ => false) box14882_3_gram6_right = true :=
  Tree.checkToFrom_close_eq box14882_3_gram8_run (by decide +kernel)

def box14882_3_gram6 : Tree 12 := .split 11 0x61809287a28682658652653292738273637260727032 2 3 (33485877573762) box14882_3_gram7 box14882_3_gram8
private theorem box14882_3_gram6_checked : box14882_3_gram6.checkToFrom row14882Orientation.signs (fun _ => false) box14882_3_gram4_right = true :=
  Tree.checkToFrom_split_eq box14882_3_gram6_run box14882_3_gram6_left_eq box14882_3_gram6_right_eq box14882_3_gram7_checked box14882_3_gram8_checked

def box14882_3_gram4 : Tree 12 := .split 3 0x8265b2532130 2 7 (40382935357842) box14882_3_gram5 box14882_3_gram6
private theorem box14882_3_gram4_checked : box14882_3_gram4.checkToFrom row14882Orientation.signs (fun _ => false) box14882_3_gram3_left = true :=
  Tree.checkToFrom_split_eq box14882_3_gram4_run box14882_3_gram4_left_eq box14882_3_gram4_right_eq box14882_3_gram5_checked box14882_3_gram6_checked

private def box14882_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_3_gram3_right.bind (run row14882Orientation.signs 1 0x7230))).map Grid.toRows)
private def box14882_3_gram9_run0 : Option (Grid 12) := box14882_3_gram9_run0Rows.map Grid.ofRows
private theorem box14882_3_gram9_run0_eq : (box14882_3_gram3_right.bind (run row14882Orientation.signs 1 0x7230)) = box14882_3_gram9_run0 := by decide +kernel

private theorem box14882_3_gram9_run : box14882_3_gram3_right.bind (run row14882Orientation.signs 1 0x7230) = box14882_3_gram9_run0 :=
  box14882_3_gram9_run0_eq

def box14882_3_gram9 : Tree 12 := .close 1 0x7230
private theorem box14882_3_gram9_checked : box14882_3_gram9.checkToFrom row14882Orientation.signs (fun _ => false) box14882_3_gram3_right = true :=
  Tree.checkToFrom_close_eq box14882_3_gram9_run (by decide +kernel)

def box14882_3_gram3 : Tree 12 := .split 0 0x0 2 3 (50143489990882) box14882_3_gram4 box14882_3_gram9
private theorem box14882_3_gram3_checked : box14882_3_gram3.checkToFrom row14882Orientation.signs (fun _ => false) box14882_3_gram2_left = true :=
  Tree.checkToFrom_split_eq box14882_3_gram3_run box14882_3_gram3_left_eq box14882_3_gram3_right_eq box14882_3_gram4_checked box14882_3_gram9_checked

private def box14882_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_3_gram2_right.bind (run row14882Orientation.signs 1 0x6372))).map Grid.toRows)
private def box14882_3_gram10_run0 : Option (Grid 12) := box14882_3_gram10_run0Rows.map Grid.ofRows
private theorem box14882_3_gram10_run0_eq : (box14882_3_gram2_right.bind (run row14882Orientation.signs 1 0x6372)) = box14882_3_gram10_run0 := by decide +kernel

private theorem box14882_3_gram10_run : box14882_3_gram2_right.bind (run row14882Orientation.signs 1 0x6372) = box14882_3_gram10_run0 :=
  box14882_3_gram10_run0_eq

private def box14882_3_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_3_gram10_run0 0 0 2 3 (50143489990882) false).map Grid.toRows)
private def box14882_3_gram10_left : Option (Grid 12) := box14882_3_gram10_leftRows.map Grid.ofRows
private theorem box14882_3_gram10_left_eq : splitChild? row14882Orientation.signs box14882_3_gram10_run0 0 0 2 3 (50143489990882) false = box14882_3_gram10_left := by decide +kernel

private def box14882_3_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_3_gram10_run0 0 0 2 3 (50143489990882) true).map Grid.toRows)
private def box14882_3_gram10_right : Option (Grid 12) := box14882_3_gram10_rightRows.map Grid.ofRows
private theorem box14882_3_gram10_right_eq : splitChild? row14882Orientation.signs box14882_3_gram10_run0 0 0 2 3 (50143489990882) true = box14882_3_gram10_right := by decide +kernel

private def box14882_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_3_gram10_left.bind (run row14882Orientation.signs 4 0xb8328265b2536532))).map Grid.toRows)
private def box14882_3_gram11_run0 : Option (Grid 12) := box14882_3_gram11_run0Rows.map Grid.ofRows
private theorem box14882_3_gram11_run0_eq : (box14882_3_gram10_left.bind (run row14882Orientation.signs 4 0xb8328265b2536532)) = box14882_3_gram11_run0 := by decide +kernel

private theorem box14882_3_gram11_run : box14882_3_gram10_left.bind (run row14882Orientation.signs 4 0xb8328265b2536532) = box14882_3_gram11_run0 :=
  box14882_3_gram11_run0_eq

private def box14882_3_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_3_gram11_run0 0 0 2 7 (87492275760242) false).map Grid.toRows)
private def box14882_3_gram11_left : Option (Grid 12) := box14882_3_gram11_leftRows.map Grid.ofRows
private theorem box14882_3_gram11_left_eq : splitChild? row14882Orientation.signs box14882_3_gram11_run0 0 0 2 7 (87492275760242) false = box14882_3_gram11_left := by decide +kernel

private def box14882_3_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_3_gram11_run0 0 0 2 7 (87492275760242) true).map Grid.toRows)
private def box14882_3_gram11_right : Option (Grid 12) := box14882_3_gram11_rightRows.map Grid.ofRows
private theorem box14882_3_gram11_right_eq : splitChild? row14882Orientation.signs box14882_3_gram11_run0 0 0 2 7 (87492275760242) true = box14882_3_gram11_right := by decide +kernel

private def box14882_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_3_gram11_left.bind (run row14882Orientation.signs 9 0xb187b285b897b97261809273827363726072))).map Grid.toRows)
private def box14882_3_gram12_run0 : Option (Grid 12) := box14882_3_gram12_run0Rows.map Grid.ofRows
private theorem box14882_3_gram12_run0_eq : (box14882_3_gram11_left.bind (run row14882Orientation.signs 9 0xb187b285b897b97261809273827363726072)) = box14882_3_gram12_run0 := by decide +kernel

private theorem box14882_3_gram12_run : box14882_3_gram11_left.bind (run row14882Orientation.signs 9 0xb187b285b897b97261809273827363726072) = box14882_3_gram12_run0 :=
  box14882_3_gram12_run0_eq

private def box14882_3_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_3_gram12_run0 0 0 2 3 (33485877573762) false).map Grid.toRows)
private def box14882_3_gram12_left : Option (Grid 12) := box14882_3_gram12_leftRows.map Grid.ofRows
private theorem box14882_3_gram12_left_eq : splitChild? row14882Orientation.signs box14882_3_gram12_run0 0 0 2 3 (33485877573762) false = box14882_3_gram12_left := by decide +kernel

private def box14882_3_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_3_gram12_run0 0 0 2 3 (33485877573762) true).map Grid.toRows)
private def box14882_3_gram12_right : Option (Grid 12) := box14882_3_gram12_rightRows.map Grid.ofRows
private theorem box14882_3_gram12_right_eq : splitChild? row14882Orientation.signs box14882_3_gram12_run0 0 0 2 3 (33485877573762) true = box14882_3_gram12_right := by decide +kernel

private def box14882_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_3_gram12_left.bind (run row14882Orientation.signs 25 0xb1a4ba93a193a362b132a281a861a1b4b253ba92a892b9728652b13261325386a286826592738273b253b372637265322130))).map Grid.toRows)
private def box14882_3_gram13_run0 : Option (Grid 12) := box14882_3_gram13_run0Rows.map Grid.ofRows
private theorem box14882_3_gram13_run0_eq : (box14882_3_gram12_left.bind (run row14882Orientation.signs 25 0xb1a4ba93a193a362b132a281a861a1b4b253ba92a892b9728652b13261325386a286826592738273b253b372637265322130)) = box14882_3_gram13_run0 := by decide +kernel

private theorem box14882_3_gram13_run : box14882_3_gram12_left.bind (run row14882Orientation.signs 25 0xb1a4ba93a193a362b132a281a861a1b4b253ba92a892b9728652b13261325386a286826592738273b253b372637265322130) = box14882_3_gram13_run0 :=
  box14882_3_gram13_run0_eq

def box14882_3_gram13 : Tree 12 := .close 25 0xb1a4ba93a193a362b132a281a861a1b4b253ba92a892b9728652b13261325386a286826592738273b253b372637265322130
private theorem box14882_3_gram13_checked : box14882_3_gram13.checkToFrom row14882Orientation.signs (fun _ => false) box14882_3_gram12_left = true :=
  Tree.checkToFrom_close_eq box14882_3_gram13_run (by decide +kernel)

private def box14882_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_3_gram12_right.bind (run row14882Orientation.signs 31 0x81a0a890a180a1b4a0b48193ba92a892b972a062b132b032603240b19130b097b187a286b2858193927382739173907380736372b13271327032b0212130))).map Grid.toRows)
private def box14882_3_gram14_run0 : Option (Grid 12) := box14882_3_gram14_run0Rows.map Grid.ofRows
private theorem box14882_3_gram14_run0_eq : (box14882_3_gram12_right.bind (run row14882Orientation.signs 31 0x81a0a890a180a1b4a0b48193ba92a892b972a062b132b032603240b19130b097b187a286b2858193927382739173907380736372b13271327032b0212130)) = box14882_3_gram14_run0 := by decide +kernel

private theorem box14882_3_gram14_run : box14882_3_gram12_right.bind (run row14882Orientation.signs 31 0x81a0a890a180a1b4a0b48193ba92a892b972a062b132b032603240b19130b097b187a286b2858193927382739173907380736372b13271327032b0212130) = box14882_3_gram14_run0 :=
  box14882_3_gram14_run0_eq

def box14882_3_gram14 : Tree 12 := .close 31 0x81a0a890a180a1b4a0b48193ba92a892b972a062b132b032603240b19130b097b187a286b2858193927382739173907380736372b13271327032b0212130
private theorem box14882_3_gram14_checked : box14882_3_gram14.checkToFrom row14882Orientation.signs (fun _ => false) box14882_3_gram12_right = true :=
  Tree.checkToFrom_close_eq box14882_3_gram14_run (by decide +kernel)

def box14882_3_gram12 : Tree 12 := .split 9 0xb187b285b897b97261809273827363726072 2 3 (33485877573762) box14882_3_gram13 box14882_3_gram14
private theorem box14882_3_gram12_checked : box14882_3_gram12.checkToFrom row14882Orientation.signs (fun _ => false) box14882_3_gram11_left = true :=
  Tree.checkToFrom_split_eq box14882_3_gram12_run box14882_3_gram12_left_eq box14882_3_gram12_right_eq box14882_3_gram13_checked box14882_3_gram14_checked

private def box14882_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_3_gram11_right.bind (run row14882Orientation.signs 3 0xb897b9729273))).map Grid.toRows)
private def box14882_3_gram15_run0 : Option (Grid 12) := box14882_3_gram15_run0Rows.map Grid.ofRows
private theorem box14882_3_gram15_run0_eq : (box14882_3_gram11_right.bind (run row14882Orientation.signs 3 0xb897b9729273)) = box14882_3_gram15_run0 := by decide +kernel

private theorem box14882_3_gram15_run : box14882_3_gram11_right.bind (run row14882Orientation.signs 3 0xb897b9729273) = box14882_3_gram15_run0 :=
  box14882_3_gram15_run0_eq

private def box14882_3_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_3_gram15_run0 0 0 2 3 (33485877573762) false).map Grid.toRows)
private def box14882_3_gram15_left : Option (Grid 12) := box14882_3_gram15_leftRows.map Grid.ofRows
private theorem box14882_3_gram15_left_eq : splitChild? row14882Orientation.signs box14882_3_gram15_run0 0 0 2 3 (33485877573762) false = box14882_3_gram15_left := by decide +kernel

private def box14882_3_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_3_gram15_run0 0 0 2 3 (33485877573762) true).map Grid.toRows)
private def box14882_3_gram15_right : Option (Grid 12) := box14882_3_gram15_rightRows.map Grid.ofRows
private theorem box14882_3_gram15_right_eq : splitChild? row14882Orientation.signs box14882_3_gram15_run0 0 0 2 3 (33485877573762) true = box14882_3_gram15_right := by decide +kernel

private def box14882_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_3_gram15_left.bind (run row14882Orientation.signs 16 0xa193a362a271a7b6a1b4ba92b972b632a28692738273b253b3726372b1322130))).map Grid.toRows)
private def box14882_3_gram16_run0 : Option (Grid 12) := box14882_3_gram16_run0Rows.map Grid.ofRows
private theorem box14882_3_gram16_run0_eq : (box14882_3_gram15_left.bind (run row14882Orientation.signs 16 0xa193a362a271a7b6a1b4ba92b972b632a28692738273b253b3726372b1322130)) = box14882_3_gram16_run0 := by decide +kernel

private theorem box14882_3_gram16_run : box14882_3_gram15_left.bind (run row14882Orientation.signs 16 0xa193a362a271a7b6a1b4ba92b972b632a28692738273b253b3726372b1322130) = box14882_3_gram16_run0 :=
  box14882_3_gram16_run0_eq

def box14882_3_gram16 : Tree 12 := .close 16 0xa193a362a271a7b6a1b4ba92b972b632a28692738273b253b3726372b1322130
private theorem box14882_3_gram16_checked : box14882_3_gram16.checkToFrom row14882Orientation.signs (fun _ => false) box14882_3_gram15_left = true :=
  Tree.checkToFrom_close_eq box14882_3_gram16_run (by decide +kernel)

private def box14882_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_3_gram15_right.bind (run row14882Orientation.signs 24 0xa821a890a810a1b4a0b4ba92a892a062b132b032603240b1b097b187a286b285927382738073637271327032b0212130))).map Grid.toRows)
private def box14882_3_gram17_run0 : Option (Grid 12) := box14882_3_gram17_run0Rows.map Grid.ofRows
private theorem box14882_3_gram17_run0_eq : (box14882_3_gram15_right.bind (run row14882Orientation.signs 24 0xa821a890a810a1b4a0b4ba92a892a062b132b032603240b1b097b187a286b285927382738073637271327032b0212130)) = box14882_3_gram17_run0 := by decide +kernel

private theorem box14882_3_gram17_run : box14882_3_gram15_right.bind (run row14882Orientation.signs 24 0xa821a890a810a1b4a0b4ba92a892a062b132b032603240b1b097b187a286b285927382738073637271327032b0212130) = box14882_3_gram17_run0 :=
  box14882_3_gram17_run0_eq

def box14882_3_gram17 : Tree 12 := .close 24 0xa821a890a810a1b4a0b4ba92a892a062b132b032603240b1b097b187a286b285927382738073637271327032b0212130
private theorem box14882_3_gram17_checked : box14882_3_gram17.checkToFrom row14882Orientation.signs (fun _ => false) box14882_3_gram15_right = true :=
  Tree.checkToFrom_close_eq box14882_3_gram17_run (by decide +kernel)

def box14882_3_gram15 : Tree 12 := .split 3 0xb897b9729273 2 3 (33485877573762) box14882_3_gram16 box14882_3_gram17
private theorem box14882_3_gram15_checked : box14882_3_gram15.checkToFrom row14882Orientation.signs (fun _ => false) box14882_3_gram11_right = true :=
  Tree.checkToFrom_split_eq box14882_3_gram15_run box14882_3_gram15_left_eq box14882_3_gram15_right_eq box14882_3_gram16_checked box14882_3_gram17_checked

def box14882_3_gram11 : Tree 12 := .split 4 0xb8328265b2536532 2 7 (87492275760242) box14882_3_gram12 box14882_3_gram15
private theorem box14882_3_gram11_checked : box14882_3_gram11.checkToFrom row14882Orientation.signs (fun _ => false) box14882_3_gram10_left = true :=
  Tree.checkToFrom_split_eq box14882_3_gram11_run box14882_3_gram11_left_eq box14882_3_gram11_right_eq box14882_3_gram12_checked box14882_3_gram15_checked

private def box14882_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_3_gram10_right.bind (run row14882Orientation.signs 32 0xb1a4ba92b972a172a762a281a890b187a296a0869683927390738073b253a89296726372a0629271327072307130a28692738273b87260727032827172302130))).map Grid.toRows)
private def box14882_3_gram18_run0 : Option (Grid 12) := box14882_3_gram18_run0Rows.map Grid.ofRows
private theorem box14882_3_gram18_run0_eq : (box14882_3_gram10_right.bind (run row14882Orientation.signs 32 0xb1a4ba92b972a172a762a281a890b187a296a0869683927390738073b253a89296726372a0629271327072307130a28692738273b87260727032827172302130)) = box14882_3_gram18_run0 := by decide +kernel

private theorem box14882_3_gram18_run : box14882_3_gram10_right.bind (run row14882Orientation.signs 32 0xb1a4ba92b972a172a762a281a890b187a296a0869683927390738073b253a89296726372a0629271327072307130a28692738273b87260727032827172302130) = box14882_3_gram18_run0 :=
  box14882_3_gram18_run0_eq

def box14882_3_gram18 : Tree 12 := .close 32 0xb1a4ba92b972a172a762a281a890b187a296a0869683927390738073b253a89296726372a0629271327072307130a28692738273b87260727032827172302130
private theorem box14882_3_gram18_checked : box14882_3_gram18.checkToFrom row14882Orientation.signs (fun _ => false) box14882_3_gram10_right = true :=
  Tree.checkToFrom_close_eq box14882_3_gram18_run (by decide +kernel)

def box14882_3_gram10 : Tree 12 := .split 1 0x6372 2 3 (50143489990882) box14882_3_gram11 box14882_3_gram18
private theorem box14882_3_gram10_checked : box14882_3_gram10.checkToFrom row14882Orientation.signs (fun _ => false) box14882_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box14882_3_gram10_run box14882_3_gram10_left_eq box14882_3_gram10_right_eq box14882_3_gram11_checked box14882_3_gram18_checked

def box14882_3_gram2 : Tree 12 := .split 4 0x6120658292712130 2 7 (63937605559042) box14882_3_gram3 box14882_3_gram10
private theorem box14882_3_gram2_checked : box14882_3_gram2.checkToFrom row14882Orientation.signs (fun _ => false) box14882_3_gram1_left = true :=
  Tree.checkToFrom_split_eq box14882_3_gram2_run box14882_3_gram2_left_eq box14882_3_gram2_right_eq box14882_3_gram3_checked box14882_3_gram10_checked

private def box14882_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_3_gram1_right.bind (run row14882Orientation.signs 1 0x7230))).map Grid.toRows)
private def box14882_3_gram19_run0 : Option (Grid 12) := box14882_3_gram19_run0Rows.map Grid.ofRows
private theorem box14882_3_gram19_run0_eq : (box14882_3_gram1_right.bind (run row14882Orientation.signs 1 0x7230)) = box14882_3_gram19_run0 := by decide +kernel

private theorem box14882_3_gram19_run : box14882_3_gram1_right.bind (run row14882Orientation.signs 1 0x7230) = box14882_3_gram19_run0 :=
  box14882_3_gram19_run0_eq

def box14882_3_gram19 : Tree 12 := .close 1 0x7230
private theorem box14882_3_gram19_checked : box14882_3_gram19.checkToFrom row14882Orientation.signs (fun _ => false) box14882_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box14882_3_gram19_run (by decide +kernel)

def box14882_3_gram1 : Tree 12 := .split 0 0x0 2 3 (83458714825123) box14882_3_gram2 box14882_3_gram19
private theorem box14882_3_gram1_checked : box14882_3_gram1.checkToFrom row14882Orientation.signs (fun _ => false) box14882_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box14882_3_gram1_run box14882_3_gram1_left_eq box14882_3_gram1_right_eq box14882_3_gram2_checked box14882_3_gram19_checked

private def box14882_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_3_gram0_right.bind (run row14882Orientation.signs 13 0x321051877521213032102130321092b732b7b987b187a276b872))).map Grid.toRows)
private def box14882_3_gram20_run0 : Option (Grid 12) := box14882_3_gram20_run0Rows.map Grid.ofRows
private theorem box14882_3_gram20_run0_eq : (box14882_3_gram0_right.bind (run row14882Orientation.signs 13 0x321051877521213032102130321092b732b7b987b187a276b872)) = box14882_3_gram20_run0 := by decide +kernel

private theorem box14882_3_gram20_run : box14882_3_gram0_right.bind (run row14882Orientation.signs 13 0x321051877521213032102130321092b732b7b987b187a276b872) = box14882_3_gram20_run0 :=
  box14882_3_gram20_run0_eq

private def box14882_3_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_3_gram20_run0 0 0 2 3 (77494529144144) false).map Grid.toRows)
private def box14882_3_gram20_left : Option (Grid 12) := box14882_3_gram20_leftRows.map Grid.ofRows
private theorem box14882_3_gram20_left_eq : splitChild? row14882Orientation.signs box14882_3_gram20_run0 0 0 2 3 (77494529144144) false = box14882_3_gram20_left := by decide +kernel

private def box14882_3_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_3_gram20_run0 0 0 2 3 (77494529144144) true).map Grid.toRows)
private def box14882_3_gram20_right : Option (Grid 12) := box14882_3_gram20_rightRows.map Grid.ofRows
private theorem box14882_3_gram20_right_eq : splitChild? row14882Orientation.signs box14882_3_gram20_run0 0 0 2 3 (77494529144144) true = box14882_3_gram20_right := by decide +kernel

private def box14882_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_3_gram20_left.bind (run row14882Orientation.signs 2 0x92312130))).map Grid.toRows)
private def box14882_3_gram21_run0 : Option (Grid 12) := box14882_3_gram21_run0Rows.map Grid.ofRows
private theorem box14882_3_gram21_run0_eq : (box14882_3_gram20_left.bind (run row14882Orientation.signs 2 0x92312130)) = box14882_3_gram21_run0 := by decide +kernel

private theorem box14882_3_gram21_run : box14882_3_gram20_left.bind (run row14882Orientation.signs 2 0x92312130) = box14882_3_gram21_run0 :=
  box14882_3_gram21_run0_eq

private def box14882_3_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_3_gram21_run0 0 0 2 7 (135757783701891) false).map Grid.toRows)
private def box14882_3_gram21_left : Option (Grid 12) := box14882_3_gram21_leftRows.map Grid.ofRows
private theorem box14882_3_gram21_left_eq : splitChild? row14882Orientation.signs box14882_3_gram21_run0 0 0 2 7 (135757783701891) false = box14882_3_gram21_left := by decide +kernel

private def box14882_3_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_3_gram21_run0 0 0 2 7 (135757783701891) true).map Grid.toRows)
private def box14882_3_gram21_right : Option (Grid 12) := box14882_3_gram21_rightRows.map Grid.ofRows
private theorem box14882_3_gram21_right_eq : splitChild? row14882Orientation.signs box14882_3_gram21_run0 0 0 2 7 (135757783701891) true = box14882_3_gram21_right := by decide +kernel

private def box14882_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_3_gram21_left.bind (run row14882Orientation.signs 4 0xba92b972b2979273))).map Grid.toRows)
private def box14882_3_gram22_run0 : Option (Grid 12) := box14882_3_gram22_run0Rows.map Grid.ofRows
private theorem box14882_3_gram22_run0_eq : (box14882_3_gram21_left.bind (run row14882Orientation.signs 4 0xba92b972b2979273)) = box14882_3_gram22_run0 := by decide +kernel

private theorem box14882_3_gram22_run : box14882_3_gram21_left.bind (run row14882Orientation.signs 4 0xba92b972b2979273) = box14882_3_gram22_run0 :=
  box14882_3_gram22_run0_eq

private def box14882_3_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_3_gram22_run0 0 0 2 3 (53181315808311) false).map Grid.toRows)
private def box14882_3_gram22_left : Option (Grid 12) := box14882_3_gram22_leftRows.map Grid.ofRows
private theorem box14882_3_gram22_left_eq : splitChild? row14882Orientation.signs box14882_3_gram22_run0 0 0 2 3 (53181315808311) false = box14882_3_gram22_left := by decide +kernel

private def box14882_3_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_3_gram22_run0 0 0 2 3 (53181315808311) true).map Grid.toRows)
private def box14882_3_gram22_right : Option (Grid 12) := box14882_3_gram22_rightRows.map Grid.ofRows
private theorem box14882_3_gram22_right_eq : splitChild? row14882Orientation.signs box14882_3_gram22_run0 0 0 2 3 (53181315808311) true = box14882_3_gram22_right := by decide +kernel

private def box14882_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_3_gram22_left.bind (run row14882Orientation.signs 17 0xb1a4a193ba92b972a362b132a281a896a1b4968392738273b253b3726372b1322130))).map Grid.toRows)
private def box14882_3_gram23_run0 : Option (Grid 12) := box14882_3_gram23_run0Rows.map Grid.ofRows
private theorem box14882_3_gram23_run0_eq : (box14882_3_gram22_left.bind (run row14882Orientation.signs 17 0xb1a4a193ba92b972a362b132a281a896a1b4968392738273b253b3726372b1322130)) = box14882_3_gram23_run0 := by decide +kernel

private theorem box14882_3_gram23_run : box14882_3_gram22_left.bind (run row14882Orientation.signs 17 0xb1a4a193ba92b972a362b132a281a896a1b4968392738273b253b3726372b1322130) = box14882_3_gram23_run0 :=
  box14882_3_gram23_run0_eq

def box14882_3_gram23 : Tree 12 := .close 17 0xb1a4a193ba92b972a362b132a281a896a1b4968392738273b253b3726372b1322130
private theorem box14882_3_gram23_checked : box14882_3_gram23.checkToFrom row14882Orientation.signs (fun _ => false) box14882_3_gram22_left = true :=
  Tree.checkToFrom_close_eq box14882_3_gram23_run (by decide +kernel)

private def box14882_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_3_gram22_right.bind (run row14882Orientation.signs 23 0xa193917371a2a762a362a281a871a7219130a286a1b48193827391739073ba92b9726372b1327132703292712130))).map Grid.toRows)
private def box14882_3_gram24_run0 : Option (Grid 12) := box14882_3_gram24_run0Rows.map Grid.ofRows
private theorem box14882_3_gram24_run0_eq : (box14882_3_gram22_right.bind (run row14882Orientation.signs 23 0xa193917371a2a762a362a281a871a7219130a286a1b48193827391739073ba92b9726372b1327132703292712130)) = box14882_3_gram24_run0 := by decide +kernel

private theorem box14882_3_gram24_run : box14882_3_gram22_right.bind (run row14882Orientation.signs 23 0xa193917371a2a762a362a281a871a7219130a286a1b48193827391739073ba92b9726372b1327132703292712130) = box14882_3_gram24_run0 :=
  box14882_3_gram24_run0_eq

def box14882_3_gram24 : Tree 12 := .close 23 0xa193917371a2a762a362a281a871a7219130a286a1b48193827391739073ba92b9726372b1327132703292712130
private theorem box14882_3_gram24_checked : box14882_3_gram24.checkToFrom row14882Orientation.signs (fun _ => false) box14882_3_gram22_right = true :=
  Tree.checkToFrom_close_eq box14882_3_gram24_run (by decide +kernel)

def box14882_3_gram22 : Tree 12 := .split 4 0xba92b972b2979273 2 3 (53181315808311) box14882_3_gram23 box14882_3_gram24
private theorem box14882_3_gram22_checked : box14882_3_gram22.checkToFrom row14882Orientation.signs (fun _ => false) box14882_3_gram21_left = true :=
  Tree.checkToFrom_split_eq box14882_3_gram22_run box14882_3_gram22_left_eq box14882_3_gram22_right_eq box14882_3_gram23_checked box14882_3_gram24_checked

private def box14882_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_3_gram21_right.bind (run row14882Orientation.signs 12 0xb1a4ba92b182a182b9728231213092b732b7a27672b3b273))).map Grid.toRows)
private def box14882_3_gram25_run0 : Option (Grid 12) := box14882_3_gram25_run0Rows.map Grid.ofRows
private theorem box14882_3_gram25_run0_eq : (box14882_3_gram21_right.bind (run row14882Orientation.signs 12 0xb1a4ba92b182a182b9728231213092b732b7a27672b3b273)) = box14882_3_gram25_run0 := by decide +kernel

private theorem box14882_3_gram25_run : box14882_3_gram21_right.bind (run row14882Orientation.signs 12 0xb1a4ba92b182a182b9728231213092b732b7a27672b3b273) = box14882_3_gram25_run0 :=
  box14882_3_gram25_run0_eq

def box14882_3_gram25 : Tree 12 := .close 12 0xb1a4ba92b182a182b9728231213092b732b7a27672b3b273
private theorem box14882_3_gram25_checked : box14882_3_gram25.checkToFrom row14882Orientation.signs (fun _ => false) box14882_3_gram21_right = true :=
  Tree.checkToFrom_close_eq box14882_3_gram25_run (by decide +kernel)

def box14882_3_gram21 : Tree 12 := .split 2 0x92312130 2 7 (135757783701891) box14882_3_gram22 box14882_3_gram25
private theorem box14882_3_gram21_checked : box14882_3_gram21.checkToFrom row14882Orientation.signs (fun _ => false) box14882_3_gram20_left = true :=
  Tree.checkToFrom_split_eq box14882_3_gram21_run box14882_3_gram21_left_eq box14882_3_gram21_right_eq box14882_3_gram22_checked box14882_3_gram25_checked

private def box14882_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_3_gram20_right.bind (run row14882Orientation.signs 30 0xb1a4b19391b2ba92a182b972b132823192b032b0b23072302130b320321072b970b992b7b097b987a276b87572b3b032b27192717521b02172302130))).map Grid.toRows)
private def box14882_3_gram26_run0 : Option (Grid 12) := box14882_3_gram26_run0Rows.map Grid.ofRows
private theorem box14882_3_gram26_run0_eq : (box14882_3_gram20_right.bind (run row14882Orientation.signs 30 0xb1a4b19391b2ba92a182b972b132823192b032b0b23072302130b320321072b970b992b7b097b987a276b87572b3b032b27192717521b02172302130)) = box14882_3_gram26_run0 := by decide +kernel

private theorem box14882_3_gram26_run : box14882_3_gram20_right.bind (run row14882Orientation.signs 30 0xb1a4b19391b2ba92a182b972b132823192b032b0b23072302130b320321072b970b992b7b097b987a276b87572b3b032b27192717521b02172302130) = box14882_3_gram26_run0 :=
  box14882_3_gram26_run0_eq

def box14882_3_gram26 : Tree 12 := .close 30 0xb1a4b19391b2ba92a182b972b132823192b032b0b23072302130b320321072b970b992b7b097b987a276b87572b3b032b27192717521b02172302130
private theorem box14882_3_gram26_checked : box14882_3_gram26.checkToFrom row14882Orientation.signs (fun _ => false) box14882_3_gram20_right = true :=
  Tree.checkToFrom_close_eq box14882_3_gram26_run (by decide +kernel)

def box14882_3_gram20 : Tree 12 := .split 13 0x321051877521213032102130321092b732b7b987b187a276b872 2 3 (77494529144144) box14882_3_gram21 box14882_3_gram26
private theorem box14882_3_gram20_checked : box14882_3_gram20.checkToFrom row14882Orientation.signs (fun _ => false) box14882_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box14882_3_gram20_run box14882_3_gram20_left_eq box14882_3_gram20_right_eq box14882_3_gram21_checked box14882_3_gram26_checked

def box14882_3_gram0 : Tree 12 := .split 4 0x928675b35183b973 2 7 (111046945961443) box14882_3_gram1 box14882_3_gram20
private theorem box14882_3_gram0_checked : box14882_3_gram0.checkToFrom row14882Orientation.signs (fun _ => false) box14882_3_start = true :=
  Tree.checkToFrom_split_eq box14882_3_gram0_run box14882_3_gram0_left_eq box14882_3_gram0_right_eq box14882_3_gram1_checked box14882_3_gram20_checked

def box14882_3 : CoherenceTree 12 := .box box14882_3_gram0

theorem box14882_3_checked : box14882_3.withAngles row14882Pattern row14882Orientation.signs row14882Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14882Pattern) (s := row14882Orientation.signs) (cuts := row14882Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box14882_3_gram0)
    box14882_3_start_eq box14882_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
