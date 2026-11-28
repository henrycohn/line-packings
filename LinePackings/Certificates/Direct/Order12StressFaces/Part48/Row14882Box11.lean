module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part48.Row14882Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part48.Row14882Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 14882 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box14882_11_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row14882Pattern row14882Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box14882_11_start : Option (Grid 12) := box14882_11_startRows.map Grid.ofRows
private theorem box14882_11_start_eq : (some (angleStart row14882Pattern row14882Cuts (207851678114774, 208221114021707))) = box14882_11_start := by decide +kernel

private def box14882_11_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_11_start.bind (run row14882Orientation.signs 6 0x32106397a28692865183b973))).map Grid.toRows)
private def box14882_11_gram0_run0 : Option (Grid 12) := box14882_11_gram0_run0Rows.map Grid.ofRows
private theorem box14882_11_gram0_run0_eq : (box14882_11_start.bind (run row14882Orientation.signs 6 0x32106397a28692865183b973)) = box14882_11_gram0_run0 := by decide +kernel

private theorem box14882_11_gram0_run : box14882_11_start.bind (run row14882Orientation.signs 6 0x32106397a28692865183b973) = box14882_11_gram0_run0 :=
  box14882_11_gram0_run0_eq

private def box14882_11_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_11_gram0_run0 0 0 2 7 (115052523533644) false).map Grid.toRows)
private def box14882_11_gram0_left : Option (Grid 12) := box14882_11_gram0_leftRows.map Grid.ofRows
private theorem box14882_11_gram0_left_eq : splitChild? row14882Orientation.signs box14882_11_gram0_run0 0 0 2 7 (115052523533644) false = box14882_11_gram0_left := by decide +kernel

private def box14882_11_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_11_gram0_run0 0 0 2 7 (115052523533644) true).map Grid.toRows)
private def box14882_11_gram0_right : Option (Grid 12) := box14882_11_gram0_rightRows.map Grid.ofRows
private theorem box14882_11_gram0_right_eq : splitChild? row14882Orientation.signs box14882_11_gram0_run0 0 0 2 7 (115052523533644) true = box14882_11_gram0_right := by decide +kernel

private theorem box14882_11_gram1_run : box14882_11_gram0_left.bind (run row14882Orientation.signs 0 0x0) = box14882_11_gram0_left :=
  run_from_zero row14882Orientation.signs 0 box14882_11_gram0_left

private def box14882_11_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_11_gram0_left 0 0 2 3 (89969325270949) false).map Grid.toRows)
private def box14882_11_gram1_left : Option (Grid 12) := box14882_11_gram1_leftRows.map Grid.ofRows
private theorem box14882_11_gram1_left_eq : splitChild? row14882Orientation.signs box14882_11_gram0_left 0 0 2 3 (89969325270949) false = box14882_11_gram1_left := by decide +kernel

private def box14882_11_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_11_gram0_left 0 0 2 3 (89969325270949) true).map Grid.toRows)
private def box14882_11_gram1_right : Option (Grid 12) := box14882_11_gram1_rightRows.map Grid.ofRows
private theorem box14882_11_gram1_right_eq : splitChild? row14882Orientation.signs box14882_11_gram0_left 0 0 2 3 (89969325270949) true = box14882_11_gram1_right := by decide +kernel

private def box14882_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_11_gram1_left.bind (run row14882Orientation.signs 2 0x61202130))).map Grid.toRows)
private def box14882_11_gram2_run0 : Option (Grid 12) := box14882_11_gram2_run0Rows.map Grid.ofRows
private theorem box14882_11_gram2_run0_eq : (box14882_11_gram1_left.bind (run row14882Orientation.signs 2 0x61202130)) = box14882_11_gram2_run0 := by decide +kernel

private theorem box14882_11_gram2_run : box14882_11_gram1_left.bind (run row14882Orientation.signs 2 0x61202130) = box14882_11_gram2_run0 :=
  box14882_11_gram2_run0_eq

private def box14882_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_11_gram2_run0 0 0 2 7 (70274246969371) false).map Grid.toRows)
private def box14882_11_gram2_left : Option (Grid 12) := box14882_11_gram2_leftRows.map Grid.ofRows
private theorem box14882_11_gram2_left_eq : splitChild? row14882Orientation.signs box14882_11_gram2_run0 0 0 2 7 (70274246969371) false = box14882_11_gram2_left := by decide +kernel

private def box14882_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_11_gram2_run0 0 0 2 7 (70274246969371) true).map Grid.toRows)
private def box14882_11_gram2_right : Option (Grid 12) := box14882_11_gram2_rightRows.map Grid.ofRows
private theorem box14882_11_gram2_right_eq : splitChild? row14882Orientation.signs box14882_11_gram2_run0 0 0 2 7 (70274246969371) true = box14882_11_gram2_right := by decide +kernel

private def box14882_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_11_gram2_left.bind (run row14882Orientation.signs 2 0x65828265))).map Grid.toRows)
private def box14882_11_gram3_run0 : Option (Grid 12) := box14882_11_gram3_run0Rows.map Grid.ofRows
private theorem box14882_11_gram3_run0_eq : (box14882_11_gram2_left.bind (run row14882Orientation.signs 2 0x65828265)) = box14882_11_gram3_run0 := by decide +kernel

private theorem box14882_11_gram3_run : box14882_11_gram2_left.bind (run row14882Orientation.signs 2 0x65828265) = box14882_11_gram3_run0 :=
  box14882_11_gram3_run0_eq

private def box14882_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_11_gram3_run0 0 0 2 3 (57732647838023) false).map Grid.toRows)
private def box14882_11_gram3_left : Option (Grid 12) := box14882_11_gram3_leftRows.map Grid.ofRows
private theorem box14882_11_gram3_left_eq : splitChild? row14882Orientation.signs box14882_11_gram3_run0 0 0 2 3 (57732647838023) false = box14882_11_gram3_left := by decide +kernel

private def box14882_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_11_gram3_run0 0 0 2 3 (57732647838023) true).map Grid.toRows)
private def box14882_11_gram3_right : Option (Grid 12) := box14882_11_gram3_rightRows.map Grid.ofRows
private theorem box14882_11_gram3_right_eq : splitChild? row14882Orientation.signs box14882_11_gram3_run0 0 0 2 3 (57732647838023) true = box14882_11_gram3_right := by decide +kernel

private def box14882_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_11_gram3_left.bind (run row14882Orientation.signs 3 0x826565322130))).map Grid.toRows)
private def box14882_11_gram4_run0 : Option (Grid 12) := box14882_11_gram4_run0Rows.map Grid.ofRows
private theorem box14882_11_gram4_run0_eq : (box14882_11_gram3_left.bind (run row14882Orientation.signs 3 0x826565322130)) = box14882_11_gram4_run0 := by decide +kernel

private theorem box14882_11_gram4_run : box14882_11_gram3_left.bind (run row14882Orientation.signs 3 0x826565322130) = box14882_11_gram4_run0 :=
  box14882_11_gram4_run0_eq

private def box14882_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_11_gram4_run0 0 0 2 7 (47885108687234) false).map Grid.toRows)
private def box14882_11_gram4_left : Option (Grid 12) := box14882_11_gram4_leftRows.map Grid.ofRows
private theorem box14882_11_gram4_left_eq : splitChild? row14882Orientation.signs box14882_11_gram4_run0 0 0 2 7 (47885108687234) false = box14882_11_gram4_left := by decide +kernel

private def box14882_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_11_gram4_run0 0 0 2 7 (47885108687234) true).map Grid.toRows)
private def box14882_11_gram4_right : Option (Grid 12) := box14882_11_gram4_rightRows.map Grid.ofRows
private theorem box14882_11_gram4_right_eq : splitChild? row14882Orientation.signs box14882_11_gram4_run0 0 0 2 7 (47885108687234) true = box14882_11_gram4_right := by decide +kernel

private def box14882_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_11_gram4_left.bind (run row14882Orientation.signs 21 0x312032989287218782658273658271827281827121303298928721878265658286527132218792738273))).map Grid.toRows)
private def box14882_11_gram5_run0 : Option (Grid 12) := box14882_11_gram5_run0Rows.map Grid.ofRows
private theorem box14882_11_gram5_run0_eq : (box14882_11_gram4_left.bind (run row14882Orientation.signs 21 0x312032989287218782658273658271827281827121303298928721878265658286527132218792738273)) = box14882_11_gram5_run0 := by decide +kernel

private theorem box14882_11_gram5_run : box14882_11_gram4_left.bind (run row14882Orientation.signs 21 0x312032989287218782658273658271827281827121303298928721878265658286527132218792738273) = box14882_11_gram5_run0 :=
  box14882_11_gram5_run0_eq

def box14882_11_gram5 : Tree 12 := .close 21 0x312032989287218782658273658271827281827121303298928721878265658286527132218792738273
private theorem box14882_11_gram5_checked : box14882_11_gram5.checkToFrom row14882Orientation.signs (fun _ => false) box14882_11_gram4_left = true :=
  Tree.checkToFrom_close_eq box14882_11_gram5_run (by decide +kernel)

private def box14882_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_11_gram4_right.bind (run row14882Orientation.signs 6 0xb897b972b872927382737032))).map Grid.toRows)
private def box14882_11_gram6_run0 : Option (Grid 12) := box14882_11_gram6_run0Rows.map Grid.ofRows
private theorem box14882_11_gram6_run0_eq : (box14882_11_gram4_right.bind (run row14882Orientation.signs 6 0xb897b972b872927382737032)) = box14882_11_gram6_run0 := by decide +kernel

private theorem box14882_11_gram6_run : box14882_11_gram4_right.bind (run row14882Orientation.signs 6 0xb897b972b872927382737032) = box14882_11_gram6_run0 :=
  box14882_11_gram6_run0_eq

private def box14882_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_11_gram6_run0 0 0 2 3 (41614309121560) false).map Grid.toRows)
private def box14882_11_gram6_left : Option (Grid 12) := box14882_11_gram6_leftRows.map Grid.ofRows
private theorem box14882_11_gram6_left_eq : splitChild? row14882Orientation.signs box14882_11_gram6_run0 0 0 2 3 (41614309121560) false = box14882_11_gram6_left := by decide +kernel

private def box14882_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_11_gram6_run0 0 0 2 3 (41614309121560) true).map Grid.toRows)
private def box14882_11_gram6_right : Option (Grid 12) := box14882_11_gram6_rightRows.map Grid.ofRows
private theorem box14882_11_gram6_right_eq : splitChild? row14882Orientation.signs box14882_11_gram6_run0 0 0 2 3 (41614309121560) true = box14882_11_gram6_right := by decide +kernel

private def box14882_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_11_gram6_left.bind (run row14882Orientation.signs 17 0xb285b372b897b972b2858265b897a7866582b9728652b632b2859273827363722130))).map Grid.toRows)
private def box14882_11_gram7_run0 : Option (Grid 12) := box14882_11_gram7_run0Rows.map Grid.ofRows
private theorem box14882_11_gram7_run0_eq : (box14882_11_gram6_left.bind (run row14882Orientation.signs 17 0xb285b372b897b972b2858265b897a7866582b9728652b632b2859273827363722130)) = box14882_11_gram7_run0 := by decide +kernel

private theorem box14882_11_gram7_run : box14882_11_gram6_left.bind (run row14882Orientation.signs 17 0xb285b372b897b972b2858265b897a7866582b9728652b632b2859273827363722130) = box14882_11_gram7_run0 :=
  box14882_11_gram7_run0_eq

private def box14882_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_11_gram7_run0 0 0 2 7 (59079677828302) false).map Grid.toRows)
private def box14882_11_gram7_left : Option (Grid 12) := box14882_11_gram7_leftRows.map Grid.ofRows
private theorem box14882_11_gram7_left_eq : splitChild? row14882Orientation.signs box14882_11_gram7_run0 0 0 2 7 (59079677828302) false = box14882_11_gram7_left := by decide +kernel

private def box14882_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_11_gram7_run0 0 0 2 7 (59079677828302) true).map Grid.toRows)
private def box14882_11_gram7_right : Option (Grid 12) := box14882_11_gram7_rightRows.map Grid.ofRows
private theorem box14882_11_gram7_right_eq : splitChild? row14882Orientation.signs box14882_11_gram7_run0 0 0 2 7 (59079677828302) true = box14882_11_gram7_right := by decide +kernel

private def box14882_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_11_gram7_left.bind (run row14882Orientation.signs 28 0xb1a4ba92b972a172a271a761618061a886b79287b187a896a296b285a1b4967392738073ba92b972b872b672637261726072b13271327032))).map Grid.toRows)
private def box14882_11_gram8_run0 : Option (Grid 12) := box14882_11_gram8_run0Rows.map Grid.ofRows
private theorem box14882_11_gram8_run0_eq : (box14882_11_gram7_left.bind (run row14882Orientation.signs 28 0xb1a4ba92b972a172a271a761618061a886b79287b187a896a296b285a1b4967392738073ba92b972b872b672637261726072b13271327032)) = box14882_11_gram8_run0 := by decide +kernel

private theorem box14882_11_gram8_run : box14882_11_gram7_left.bind (run row14882Orientation.signs 28 0xb1a4ba92b972a172a271a761618061a886b79287b187a896a296b285a1b4967392738073ba92b972b872b672637261726072b13271327032) = box14882_11_gram8_run0 :=
  box14882_11_gram8_run0_eq

def box14882_11_gram8 : Tree 12 := .close 28 0xb1a4ba92b972a172a271a761618061a886b79287b187a896a296b285a1b4967392738073ba92b972b872b672637261726072b13271327032
private theorem box14882_11_gram8_checked : box14882_11_gram8.checkToFrom row14882Orientation.signs (fun _ => false) box14882_11_gram7_left = true :=
  Tree.checkToFrom_close_eq box14882_11_gram8_run (by decide +kernel)

private def box14882_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_11_gram7_right.bind (run row14882Orientation.signs 21 0xa82121a881a6a896a296a1868265a1b4ba92b97296726532b1326132a896a296538696839273b3726372))).map Grid.toRows)
private def box14882_11_gram9_run0 : Option (Grid 12) := box14882_11_gram9_run0Rows.map Grid.ofRows
private theorem box14882_11_gram9_run0_eq : (box14882_11_gram7_right.bind (run row14882Orientation.signs 21 0xa82121a881a6a896a296a1868265a1b4ba92b97296726532b1326132a896a296538696839273b3726372)) = box14882_11_gram9_run0 := by decide +kernel

private theorem box14882_11_gram9_run : box14882_11_gram7_right.bind (run row14882Orientation.signs 21 0xa82121a881a6a896a296a1868265a1b4ba92b97296726532b1326132a896a296538696839273b3726372) = box14882_11_gram9_run0 :=
  box14882_11_gram9_run0_eq

def box14882_11_gram9 : Tree 12 := .close 21 0xa82121a881a6a896a296a1868265a1b4ba92b97296726532b1326132a896a296538696839273b3726372
private theorem box14882_11_gram9_checked : box14882_11_gram9.checkToFrom row14882Orientation.signs (fun _ => false) box14882_11_gram7_right = true :=
  Tree.checkToFrom_close_eq box14882_11_gram9_run (by decide +kernel)

def box14882_11_gram7 : Tree 12 := .split 17 0xb285b372b897b972b2858265b897a7866582b9728652b632b2859273827363722130 2 7 (59079677828302) box14882_11_gram8 box14882_11_gram9
private theorem box14882_11_gram7_checked : box14882_11_gram7.checkToFrom row14882Orientation.signs (fun _ => false) box14882_11_gram6_left = true :=
  Tree.checkToFrom_split_eq box14882_11_gram7_run box14882_11_gram7_left_eq box14882_11_gram7_right_eq box14882_11_gram8_checked box14882_11_gram9_checked

private def box14882_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_11_gram6_right.bind (run row14882Orientation.signs 30 0x81a6a896a1b48193ba92b9729672b1726172a1628652713292718271618072309130a286b28592738273817321739073807360727132703272302130))).map Grid.toRows)
private def box14882_11_gram10_run0 : Option (Grid 12) := box14882_11_gram10_run0Rows.map Grid.ofRows
private theorem box14882_11_gram10_run0_eq : (box14882_11_gram6_right.bind (run row14882Orientation.signs 30 0x81a6a896a1b48193ba92b9729672b1726172a1628652713292718271618072309130a286b28592738273817321739073807360727132703272302130)) = box14882_11_gram10_run0 := by decide +kernel

private theorem box14882_11_gram10_run : box14882_11_gram6_right.bind (run row14882Orientation.signs 30 0x81a6a896a1b48193ba92b9729672b1726172a1628652713292718271618072309130a286b28592738273817321739073807360727132703272302130) = box14882_11_gram10_run0 :=
  box14882_11_gram10_run0_eq

def box14882_11_gram10 : Tree 12 := .close 30 0x81a6a896a1b48193ba92b9729672b1726172a1628652713292718271618072309130a286b28592738273817321739073807360727132703272302130
private theorem box14882_11_gram10_checked : box14882_11_gram10.checkToFrom row14882Orientation.signs (fun _ => false) box14882_11_gram6_right = true :=
  Tree.checkToFrom_close_eq box14882_11_gram10_run (by decide +kernel)

def box14882_11_gram6 : Tree 12 := .split 6 0xb897b972b872927382737032 2 3 (41614309121560) box14882_11_gram7 box14882_11_gram10
private theorem box14882_11_gram6_checked : box14882_11_gram6.checkToFrom row14882Orientation.signs (fun _ => false) box14882_11_gram4_right = true :=
  Tree.checkToFrom_split_eq box14882_11_gram6_run box14882_11_gram6_left_eq box14882_11_gram6_right_eq box14882_11_gram7_checked box14882_11_gram10_checked

def box14882_11_gram4 : Tree 12 := .split 3 0x826565322130 2 7 (47885108687234) box14882_11_gram5 box14882_11_gram6
private theorem box14882_11_gram4_checked : box14882_11_gram4.checkToFrom row14882Orientation.signs (fun _ => false) box14882_11_gram3_left = true :=
  Tree.checkToFrom_split_eq box14882_11_gram4_run box14882_11_gram4_left_eq box14882_11_gram4_right_eq box14882_11_gram5_checked box14882_11_gram6_checked

private def box14882_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_11_gram3_right.bind (run row14882Orientation.signs 1 0x7230))).map Grid.toRows)
private def box14882_11_gram11_run0 : Option (Grid 12) := box14882_11_gram11_run0Rows.map Grid.ofRows
private theorem box14882_11_gram11_run0_eq : (box14882_11_gram3_right.bind (run row14882Orientation.signs 1 0x7230)) = box14882_11_gram11_run0 := by decide +kernel

private theorem box14882_11_gram11_run : box14882_11_gram3_right.bind (run row14882Orientation.signs 1 0x7230) = box14882_11_gram11_run0 :=
  box14882_11_gram11_run0_eq

def box14882_11_gram11 : Tree 12 := .close 1 0x7230
private theorem box14882_11_gram11_checked : box14882_11_gram11.checkToFrom row14882Orientation.signs (fun _ => false) box14882_11_gram3_right = true :=
  Tree.checkToFrom_close_eq box14882_11_gram11_run (by decide +kernel)

def box14882_11_gram3 : Tree 12 := .split 2 0x65828265 2 3 (57732647838023) box14882_11_gram4 box14882_11_gram11
private theorem box14882_11_gram3_checked : box14882_11_gram3.checkToFrom row14882Orientation.signs (fun _ => false) box14882_11_gram2_left = true :=
  Tree.checkToFrom_split_eq box14882_11_gram3_run box14882_11_gram3_left_eq box14882_11_gram3_right_eq box14882_11_gram4_checked box14882_11_gram11_checked

private theorem box14882_11_gram12_run : box14882_11_gram2_right.bind (run row14882Orientation.signs 0 0x0) = box14882_11_gram2_right :=
  run_from_zero row14882Orientation.signs 0 box14882_11_gram2_right

private def box14882_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_11_gram2_right 0 0 2 3 (57732647838023) false).map Grid.toRows)
private def box14882_11_gram12_left : Option (Grid 12) := box14882_11_gram12_leftRows.map Grid.ofRows
private theorem box14882_11_gram12_left_eq : splitChild? row14882Orientation.signs box14882_11_gram2_right 0 0 2 3 (57732647838023) false = box14882_11_gram12_left := by decide +kernel

private def box14882_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_11_gram2_right 0 0 2 3 (57732647838023) true).map Grid.toRows)
private def box14882_11_gram12_right : Option (Grid 12) := box14882_11_gram12_rightRows.map Grid.ofRows
private theorem box14882_11_gram12_right_eq : splitChild? row14882Orientation.signs box14882_11_gram2_right 0 0 2 3 (57732647838023) true = box14882_11_gram12_right := by decide +kernel

private def box14882_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_11_gram12_left.bind (run row14882Orientation.signs 6 0xb987b897b972b87292738273))).map Grid.toRows)
private def box14882_11_gram13_run0 : Option (Grid 12) := box14882_11_gram13_run0Rows.map Grid.ofRows
private theorem box14882_11_gram13_run0_eq : (box14882_11_gram12_left.bind (run row14882Orientation.signs 6 0xb987b897b972b87292738273)) = box14882_11_gram13_run0 := by decide +kernel

private theorem box14882_11_gram13_run : box14882_11_gram12_left.bind (run row14882Orientation.signs 6 0xb987b897b972b87292738273) = box14882_11_gram13_run0 :=
  box14882_11_gram13_run0_eq

private def box14882_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_11_gram13_run0 0 0 2 7 (92663385251507) false).map Grid.toRows)
private def box14882_11_gram13_left : Option (Grid 12) := box14882_11_gram13_leftRows.map Grid.ofRows
private theorem box14882_11_gram13_left_eq : splitChild? row14882Orientation.signs box14882_11_gram13_run0 0 0 2 7 (92663385251507) false = box14882_11_gram13_left := by decide +kernel

private def box14882_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_11_gram13_run0 0 0 2 7 (92663385251507) true).map Grid.toRows)
private def box14882_11_gram13_right : Option (Grid 12) := box14882_11_gram13_rightRows.map Grid.ofRows
private theorem box14882_11_gram13_right_eq : splitChild? row14882Orientation.signs box14882_11_gram13_run0 0 0 2 7 (92663385251507) true = box14882_11_gram13_right := by decide +kernel

private def box14882_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_11_gram13_left.bind (run row14882Orientation.signs 12 0x618086b7b672b632b387b285b897b9729273827363726072))).map Grid.toRows)
private def box14882_11_gram14_run0 : Option (Grid 12) := box14882_11_gram14_run0Rows.map Grid.ofRows
private theorem box14882_11_gram14_run0_eq : (box14882_11_gram13_left.bind (run row14882Orientation.signs 12 0x618086b7b672b632b387b285b897b9729273827363726072)) = box14882_11_gram14_run0 := by decide +kernel

private theorem box14882_11_gram14_run : box14882_11_gram13_left.bind (run row14882Orientation.signs 12 0x618086b7b672b632b387b285b897b9729273827363726072) = box14882_11_gram14_run0 :=
  box14882_11_gram14_run0_eq

private def box14882_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_11_gram14_run0 0 0 2 3 (41614309121560) false).map Grid.toRows)
private def box14882_11_gram14_left : Option (Grid 12) := box14882_11_gram14_leftRows.map Grid.ofRows
private theorem box14882_11_gram14_left_eq : splitChild? row14882Orientation.signs box14882_11_gram14_run0 0 0 2 3 (41614309121560) false = box14882_11_gram14_left := by decide +kernel

private def box14882_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_11_gram14_run0 0 0 2 3 (41614309121560) true).map Grid.toRows)
private def box14882_11_gram14_right : Option (Grid 12) := box14882_11_gram14_rightRows.map Grid.ofRows
private theorem box14882_11_gram14_right_eq : splitChild? row14882Orientation.signs box14882_11_gram14_run0 0 0 2 3 (41614309121560) true = box14882_11_gram14_right := by decide +kernel

private def box14882_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_11_gram14_left.bind (run row14882Orientation.signs 12 0xa286b28586b7b897b972b632b13292738273b25363722130))).map Grid.toRows)
private def box14882_11_gram15_run0 : Option (Grid 12) := box14882_11_gram15_run0Rows.map Grid.ofRows
private theorem box14882_11_gram15_run0_eq : (box14882_11_gram14_left.bind (run row14882Orientation.signs 12 0xa286b28586b7b897b972b632b13292738273b25363722130)) = box14882_11_gram15_run0 := by decide +kernel

private theorem box14882_11_gram15_run : box14882_11_gram14_left.bind (run row14882Orientation.signs 12 0xa286b28586b7b897b972b632b13292738273b25363722130) = box14882_11_gram15_run0 :=
  box14882_11_gram15_run0_eq

private def box14882_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_11_gram15_run0 0 0 2 7 (81468816110439) false).map Grid.toRows)
private def box14882_11_gram15_left : Option (Grid 12) := box14882_11_gram15_leftRows.map Grid.ofRows
private theorem box14882_11_gram15_left_eq : splitChild? row14882Orientation.signs box14882_11_gram15_run0 0 0 2 7 (81468816110439) false = box14882_11_gram15_left := by decide +kernel

private def box14882_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_11_gram15_run0 0 0 2 7 (81468816110439) true).map Grid.toRows)
private def box14882_11_gram15_right : Option (Grid 12) := box14882_11_gram15_rightRows.map Grid.ofRows
private theorem box14882_11_gram15_right_eq : splitChild? row14882Orientation.signs box14882_11_gram15_run0 0 0 2 7 (81468816110439) true = box14882_11_gram15_right := by decide +kernel

private def box14882_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_11_gram15_left.bind (run row14882Orientation.signs 24 0xb1a4a193ba92a362a281a86186b7a296a1b4ba92a892b972b6729672b1326132a296a286b28596839673927382736372))).map Grid.toRows)
private def box14882_11_gram16_run0 : Option (Grid 12) := box14882_11_gram16_run0Rows.map Grid.ofRows
private theorem box14882_11_gram16_run0_eq : (box14882_11_gram15_left.bind (run row14882Orientation.signs 24 0xb1a4a193ba92a362a281a86186b7a296a1b4ba92a892b972b6729672b1326132a296a286b28596839673927382736372)) = box14882_11_gram16_run0 := by decide +kernel

private theorem box14882_11_gram16_run : box14882_11_gram15_left.bind (run row14882Orientation.signs 24 0xb1a4a193ba92a362a281a86186b7a296a1b4ba92a892b972b6729672b1326132a296a286b28596839673927382736372) = box14882_11_gram16_run0 :=
  box14882_11_gram16_run0_eq

def box14882_11_gram16 : Tree 12 := .close 24 0xb1a4a193ba92a362a281a86186b7a296a1b4ba92a892b972b6729672b1326132a296a286b28596839673927382736372
private theorem box14882_11_gram16_checked : box14882_11_gram16.checkToFrom row14882Orientation.signs (fun _ => false) box14882_11_gram15_left = true :=
  Tree.checkToFrom_close_eq box14882_11_gram16_run (by decide +kernel)

private def box14882_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_11_gram15_right.bind (run row14882Orientation.signs 18 0xa193a362a281a86186b7a296a1b4ba92a892b9729672b6326132a2969683927382736372))).map Grid.toRows)
private def box14882_11_gram17_run0 : Option (Grid 12) := box14882_11_gram17_run0Rows.map Grid.ofRows
private theorem box14882_11_gram17_run0_eq : (box14882_11_gram15_right.bind (run row14882Orientation.signs 18 0xa193a362a281a86186b7a296a1b4ba92a892b9729672b6326132a2969683927382736372)) = box14882_11_gram17_run0 := by decide +kernel

private theorem box14882_11_gram17_run : box14882_11_gram15_right.bind (run row14882Orientation.signs 18 0xa193a362a281a86186b7a296a1b4ba92a892b9729672b6326132a2969683927382736372) = box14882_11_gram17_run0 :=
  box14882_11_gram17_run0_eq

def box14882_11_gram17 : Tree 12 := .close 18 0xa193a362a281a86186b7a296a1b4ba92a892b9729672b6326132a2969683927382736372
private theorem box14882_11_gram17_checked : box14882_11_gram17.checkToFrom row14882Orientation.signs (fun _ => false) box14882_11_gram15_right = true :=
  Tree.checkToFrom_close_eq box14882_11_gram17_run (by decide +kernel)

def box14882_11_gram15 : Tree 12 := .split 12 0xa286b28586b7b897b972b632b13292738273b25363722130 2 7 (81468816110439) box14882_11_gram16 box14882_11_gram17
private theorem box14882_11_gram15_checked : box14882_11_gram15.checkToFrom row14882Orientation.signs (fun _ => false) box14882_11_gram14_left = true :=
  Tree.checkToFrom_split_eq box14882_11_gram15_run box14882_11_gram15_left_eq box14882_11_gram15_right_eq box14882_11_gram16_checked box14882_11_gram17_checked

private def box14882_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_11_gram14_right.bind (run row14882Orientation.signs 32 0x81a6a1b4b132ba90a890a180a086b285a89086b7b897b097a0868193a892b972a062b6326032913086b7a286b285927382739073807363726172b63271327032b0212130))).map Grid.toRows)
private def box14882_11_gram18_run0 : Option (Grid 12) := box14882_11_gram18_run0Rows.map Grid.ofRows
private theorem box14882_11_gram18_run0_eq : (box14882_11_gram14_right.bind (run row14882Orientation.signs 32 0x81a6a1b4b132ba90a890a180a086b285a89086b7b897b097a0868193a892b972a062b6326032913086b7a286b285927382739073807363726172b63271327032b0212130)) = box14882_11_gram18_run0 := by decide +kernel

private def box14882_11_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_11_gram18_run0.bind (run row14882Orientation.signs 2 0x81a6a1b4))).map Grid.toRows)
private def box14882_11_gram18_run32 : Option (Grid 12) := box14882_11_gram18_run32Rows.map Grid.ofRows
private theorem box14882_11_gram18_run32_eq : (box14882_11_gram18_run0.bind (run row14882Orientation.signs 2 0x81a6a1b4)) = box14882_11_gram18_run32 := by decide +kernel

private theorem box14882_11_gram18_run : box14882_11_gram14_right.bind (run row14882Orientation.signs 34 0x81a6a1b4b132ba90a890a180a086b285a89086b7b897b097a0868193a892b972a062b6326032913086b7a286b285927382739073807363726172b63271327032b0212130) = box14882_11_gram18_run32 :=
  run_from_eq row14882Orientation.signs 32 2 0x81a6a1b4b132ba90a890a180a086b285a89086b7b897b097a0868193a892b972a062b6326032913086b7a286b285927382739073807363726172b63271327032b0212130 box14882_11_gram18_run0_eq (box14882_11_gram18_run32_eq)

def box14882_11_gram18 : Tree 12 := .close 34 0x81a6a1b4b132ba90a890a180a086b285a89086b7b897b097a0868193a892b972a062b6326032913086b7a286b285927382739073807363726172b63271327032b0212130
private theorem box14882_11_gram18_checked : box14882_11_gram18.checkToFrom row14882Orientation.signs (fun _ => false) box14882_11_gram14_right = true :=
  Tree.checkToFrom_close_eq box14882_11_gram18_run (by decide +kernel)

def box14882_11_gram14 : Tree 12 := .split 12 0x618086b7b672b632b387b285b897b9729273827363726072 2 3 (41614309121560) box14882_11_gram15 box14882_11_gram18
private theorem box14882_11_gram14_checked : box14882_11_gram14.checkToFrom row14882Orientation.signs (fun _ => false) box14882_11_gram13_left = true :=
  Tree.checkToFrom_split_eq box14882_11_gram14_run box14882_11_gram14_left_eq box14882_11_gram14_right_eq box14882_11_gram15_checked box14882_11_gram18_checked

private def box14882_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_11_gram13_right.bind (run row14882Orientation.signs 4 0xb897b253b9726372))).map Grid.toRows)
private def box14882_11_gram19_run0 : Option (Grid 12) := box14882_11_gram19_run0Rows.map Grid.ofRows
private theorem box14882_11_gram19_run0_eq : (box14882_11_gram13_right.bind (run row14882Orientation.signs 4 0xb897b253b9726372)) = box14882_11_gram19_run0 := by decide +kernel

private theorem box14882_11_gram19_run : box14882_11_gram13_right.bind (run row14882Orientation.signs 4 0xb897b253b9726372) = box14882_11_gram19_run0 :=
  box14882_11_gram19_run0_eq

private def box14882_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_11_gram19_run0 0 0 2 3 (41614309121560) false).map Grid.toRows)
private def box14882_11_gram19_left : Option (Grid 12) := box14882_11_gram19_leftRows.map Grid.ofRows
private theorem box14882_11_gram19_left_eq : splitChild? row14882Orientation.signs box14882_11_gram19_run0 0 0 2 3 (41614309121560) false = box14882_11_gram19_left := by decide +kernel

private def box14882_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_11_gram19_run0 0 0 2 3 (41614309121560) true).map Grid.toRows)
private def box14882_11_gram19_right : Option (Grid 12) := box14882_11_gram19_rightRows.map Grid.ofRows
private theorem box14882_11_gram19_right_eq : splitChild? row14882Orientation.signs box14882_11_gram19_run0 0 0 2 3 (41614309121560) true = box14882_11_gram19_right := by decide +kernel

private def box14882_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_11_gram19_left.bind (run row14882Orientation.signs 30 0xb1a4ba93a193b372a362b132a281a1b4b253ba92a896a2965386a28692b3b3726532b13296b786b7b273b972b372b632b27392738273b37263722130))).map Grid.toRows)
private def box14882_11_gram20_run0 : Option (Grid 12) := box14882_11_gram20_run0Rows.map Grid.ofRows
private theorem box14882_11_gram20_run0_eq : (box14882_11_gram19_left.bind (run row14882Orientation.signs 30 0xb1a4ba93a193b372a362b132a281a1b4b253ba92a896a2965386a28692b3b3726532b13296b786b7b273b972b372b632b27392738273b37263722130)) = box14882_11_gram20_run0 := by decide +kernel

private theorem box14882_11_gram20_run : box14882_11_gram19_left.bind (run row14882Orientation.signs 30 0xb1a4ba93a193b372a362b132a281a1b4b253ba92a896a2965386a28692b3b3726532b13296b786b7b273b972b372b632b27392738273b37263722130) = box14882_11_gram20_run0 :=
  box14882_11_gram20_run0_eq

def box14882_11_gram20 : Tree 12 := .close 30 0xb1a4ba93a193b372a362b132a281a1b4b253ba92a896a2965386a28692b3b3726532b13296b786b7b273b972b372b632b27392738273b37263722130
private theorem box14882_11_gram20_checked : box14882_11_gram20.checkToFrom row14882Orientation.signs (fun _ => false) box14882_11_gram19_left = true :=
  Tree.checkToFrom_close_eq box14882_11_gram20_run (by decide +kernel)

private def box14882_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_11_gram19_right.bind (run row14882Orientation.signs 32 0xb1a4ba93a193a362a281a890a180a1b4a062b132a281a041ba90a890b387a896b285a1b49683a06240b1ba9096b786b7b897b097a286a086b972a062b632b132603286b7a286b285927382739173907380736372b632713270322130))).map Grid.toRows)
private def box14882_11_gram21_run0 : Option (Grid 12) := box14882_11_gram21_run0Rows.map Grid.ofRows
private theorem box14882_11_gram21_run0_eq : (box14882_11_gram19_right.bind (run row14882Orientation.signs 32 0xb1a4ba93a193a362a281a890a180a1b4a062b132a281a041ba90a890b387a896b285a1b49683a06240b1ba9096b786b7b897b097a286a086b972a062b632b132603286b7a286b285927382739173907380736372b632713270322130)) = box14882_11_gram21_run0 := by decide +kernel

private def box14882_11_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_11_gram21_run0.bind (run row14882Orientation.signs 14 0xb1a4ba93a193a362a281a890a180a1b4a062b132a281a041ba90a890))).map Grid.toRows)
private def box14882_11_gram21_run32 : Option (Grid 12) := box14882_11_gram21_run32Rows.map Grid.ofRows
private theorem box14882_11_gram21_run32_eq : (box14882_11_gram21_run0.bind (run row14882Orientation.signs 14 0xb1a4ba93a193a362a281a890a180a1b4a062b132a281a041ba90a890)) = box14882_11_gram21_run32 := by decide +kernel

private theorem box14882_11_gram21_run : box14882_11_gram19_right.bind (run row14882Orientation.signs 46 0xb1a4ba93a193a362a281a890a180a1b4a062b132a281a041ba90a890b387a896b285a1b49683a06240b1ba9096b786b7b897b097a286a086b972a062b632b132603286b7a286b285927382739173907380736372b632713270322130) = box14882_11_gram21_run32 :=
  run_from_eq row14882Orientation.signs 32 14 0xb1a4ba93a193a362a281a890a180a1b4a062b132a281a041ba90a890b387a896b285a1b49683a06240b1ba9096b786b7b897b097a286a086b972a062b632b132603286b7a286b285927382739173907380736372b632713270322130 box14882_11_gram21_run0_eq (box14882_11_gram21_run32_eq)

def box14882_11_gram21 : Tree 12 := .close 46 0xb1a4ba93a193a362a281a890a180a1b4a062b132a281a041ba90a890b387a896b285a1b49683a06240b1ba9096b786b7b897b097a286a086b972a062b632b132603286b7a286b285927382739173907380736372b632713270322130
private theorem box14882_11_gram21_checked : box14882_11_gram21.checkToFrom row14882Orientation.signs (fun _ => false) box14882_11_gram19_right = true :=
  Tree.checkToFrom_close_eq box14882_11_gram21_run (by decide +kernel)

def box14882_11_gram19 : Tree 12 := .split 4 0xb897b253b9726372 2 3 (41614309121560) box14882_11_gram20 box14882_11_gram21
private theorem box14882_11_gram19_checked : box14882_11_gram19.checkToFrom row14882Orientation.signs (fun _ => false) box14882_11_gram13_right = true :=
  Tree.checkToFrom_split_eq box14882_11_gram19_run box14882_11_gram19_left_eq box14882_11_gram19_right_eq box14882_11_gram20_checked box14882_11_gram21_checked

def box14882_11_gram13 : Tree 12 := .split 6 0xb987b897b972b87292738273 2 7 (92663385251507) box14882_11_gram14 box14882_11_gram19
private theorem box14882_11_gram13_checked : box14882_11_gram13.checkToFrom row14882Orientation.signs (fun _ => false) box14882_11_gram12_left = true :=
  Tree.checkToFrom_split_eq box14882_11_gram13_run box14882_11_gram13_left_eq box14882_11_gram13_right_eq box14882_11_gram14_checked box14882_11_gram19_checked

private def box14882_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_11_gram12_right.bind (run row14882Orientation.signs 32 0x927696a494b0648064a994a6408194b084b084906480408184b0849096b7b03240b194b0b285b03240b1b897b097b187b2858193b9729672b032927182719130713084b7b897b297b097927390738073b97260727032927172307130b872703272302130))).map Grid.toRows)
private def box14882_11_gram22_run0 : Option (Grid 12) := box14882_11_gram22_run0Rows.map Grid.ofRows
private theorem box14882_11_gram22_run0_eq : (box14882_11_gram12_right.bind (run row14882Orientation.signs 32 0x927696a494b0648064a994a6408194b084b084906480408184b0849096b7b03240b194b0b285b03240b1b897b097b187b2858193b9729672b032927182719130713084b7b897b297b097927390738073b97260727032927172307130b872703272302130)) = box14882_11_gram22_run0 := by decide +kernel

private def box14882_11_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_11_gram22_run0.bind (run row14882Orientation.signs 18 0x927696a494b0648064a994a6408194b084b084906480408184b0849096b7b03240b194b0))).map Grid.toRows)
private def box14882_11_gram22_run32 : Option (Grid 12) := box14882_11_gram22_run32Rows.map Grid.ofRows
private theorem box14882_11_gram22_run32_eq : (box14882_11_gram22_run0.bind (run row14882Orientation.signs 18 0x927696a494b0648064a994a6408194b084b084906480408184b0849096b7b03240b194b0)) = box14882_11_gram22_run32 := by decide +kernel

private theorem box14882_11_gram22_run : box14882_11_gram12_right.bind (run row14882Orientation.signs 50 0x927696a494b0648064a994a6408194b084b084906480408184b0849096b7b03240b194b0b285b03240b1b897b097b187b2858193b9729672b032927182719130713084b7b897b297b097927390738073b97260727032927172307130b872703272302130) = box14882_11_gram22_run32 :=
  run_from_eq row14882Orientation.signs 32 18 0x927696a494b0648064a994a6408194b084b084906480408184b0849096b7b03240b194b0b285b03240b1b897b097b187b2858193b9729672b032927182719130713084b7b897b297b097927390738073b97260727032927172307130b872703272302130 box14882_11_gram22_run0_eq (box14882_11_gram22_run32_eq)

def box14882_11_gram22 : Tree 12 := .close 50 0x927696a494b0648064a994a6408194b084b084906480408184b0849096b7b03240b194b0b285b03240b1b897b097b187b2858193b9729672b032927182719130713084b7b897b297b097927390738073b97260727032927172307130b872703272302130
private theorem box14882_11_gram22_checked : box14882_11_gram22.checkToFrom row14882Orientation.signs (fun _ => false) box14882_11_gram12_right = true :=
  Tree.checkToFrom_close_eq box14882_11_gram22_run (by decide +kernel)

def box14882_11_gram12 : Tree 12 := .split 0 0x0 2 3 (57732647838023) box14882_11_gram13 box14882_11_gram22
private theorem box14882_11_gram12_checked : box14882_11_gram12.checkToFrom row14882Orientation.signs (fun _ => false) box14882_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box14882_11_gram12_run box14882_11_gram12_left_eq box14882_11_gram12_right_eq box14882_11_gram13_checked box14882_11_gram22_checked

def box14882_11_gram2 : Tree 12 := .split 2 0x61202130 2 7 (70274246969371) box14882_11_gram3 box14882_11_gram12
private theorem box14882_11_gram2_checked : box14882_11_gram2.checkToFrom row14882Orientation.signs (fun _ => false) box14882_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box14882_11_gram2_run box14882_11_gram2_left_eq box14882_11_gram2_right_eq box14882_11_gram3_checked box14882_11_gram12_checked

private def box14882_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_11_gram1_right.bind (run row14882Orientation.signs 1 0x7230))).map Grid.toRows)
private def box14882_11_gram23_run0 : Option (Grid 12) := box14882_11_gram23_run0Rows.map Grid.ofRows
private theorem box14882_11_gram23_run0_eq : (box14882_11_gram1_right.bind (run row14882Orientation.signs 1 0x7230)) = box14882_11_gram23_run0 := by decide +kernel

private theorem box14882_11_gram23_run : box14882_11_gram1_right.bind (run row14882Orientation.signs 1 0x7230) = box14882_11_gram23_run0 :=
  box14882_11_gram23_run0_eq

def box14882_11_gram23 : Tree 12 := .close 1 0x7230
private theorem box14882_11_gram23_checked : box14882_11_gram23.checkToFrom row14882Orientation.signs (fun _ => false) box14882_11_gram1_right = true :=
  Tree.checkToFrom_close_eq box14882_11_gram23_run (by decide +kernel)

def box14882_11_gram1 : Tree 12 := .split 0 0x0 2 3 (89969325270949) box14882_11_gram2 box14882_11_gram23
private theorem box14882_11_gram1_checked : box14882_11_gram1.checkToFrom row14882Orientation.signs (fun _ => false) box14882_11_gram0_left = true :=
  Tree.checkToFrom_split_eq box14882_11_gram1_run box14882_11_gram1_left_eq box14882_11_gram1_right_eq box14882_11_gram2_checked box14882_11_gram23_checked

private def box14882_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_11_gram0_right.bind (run row14882Orientation.signs 15 0x615221303210518775b37521213092b732b7b987b387b187a2766582b872))).map Grid.toRows)
private def box14882_11_gram24_run0 : Option (Grid 12) := box14882_11_gram24_run0Rows.map Grid.ofRows
private theorem box14882_11_gram24_run0_eq : (box14882_11_gram0_right.bind (run row14882Orientation.signs 15 0x615221303210518775b37521213092b732b7b987b387b187a2766582b872)) = box14882_11_gram24_run0 := by decide +kernel

private theorem box14882_11_gram24_run : box14882_11_gram0_right.bind (run row14882Orientation.signs 15 0x615221303210518775b37521213092b732b7b987b387b187a2766582b872) = box14882_11_gram24_run0 :=
  box14882_11_gram24_run0_eq

private def box14882_11_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_11_gram24_run0 0 0 2 3 (85501216443435) false).map Grid.toRows)
private def box14882_11_gram24_left : Option (Grid 12) := box14882_11_gram24_leftRows.map Grid.ofRows
private theorem box14882_11_gram24_left_eq : splitChild? row14882Orientation.signs box14882_11_gram24_run0 0 0 2 3 (85501216443435) false = box14882_11_gram24_left := by decide +kernel

private def box14882_11_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row14882Orientation.signs box14882_11_gram24_run0 0 0 2 3 (85501216443435) true).map Grid.toRows)
private def box14882_11_gram24_right : Option (Grid 12) := box14882_11_gram24_rightRows.map Grid.ofRows
private theorem box14882_11_gram24_right_eq : splitChild? row14882Orientation.signs box14882_11_gram24_run0 0 0 2 3 (85501216443435) true = box14882_11_gram24_right := by decide +kernel

private def box14882_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_11_gram24_left.bind (run row14882Orientation.signs 32 0x107371a2a762a281a861a89072b970b961a9a1b4a0b4807390b2ba92a892b972a1726172a762a062b132b032603240b1a28192b072b970b996b7b297b097a1b4ba92a892b972637292b072b9b297b0979273b972b632b132b032b02172b9b297b387927372b9b897b9726372b132b2739273b37272b3b273827392312130))).map Grid.toRows)
private def box14882_11_gram25_run0 : Option (Grid 12) := box14882_11_gram25_run0Rows.map Grid.ofRows
private theorem box14882_11_gram25_run0_eq : (box14882_11_gram24_left.bind (run row14882Orientation.signs 32 0x107371a2a762a281a861a89072b970b961a9a1b4a0b4807390b2ba92a892b972a1726172a762a062b132b032603240b1a28192b072b970b996b7b297b097a1b4ba92a892b972637292b072b9b297b0979273b972b632b132b032b02172b9b297b387927372b9b897b9726372b132b2739273b37272b3b273827392312130)) = box14882_11_gram25_run0 := by decide +kernel

private def box14882_11_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_11_gram25_run0.bind (run row14882Orientation.signs 31 0x107371a2a762a281a861a89072b970b961a9a1b4a0b4807390b2ba92a892b972a1726172a762a062b132b032603240b1a28192b072b970b996b7b297b097))).map Grid.toRows)
private def box14882_11_gram25_run32 : Option (Grid 12) := box14882_11_gram25_run32Rows.map Grid.ofRows
private theorem box14882_11_gram25_run32_eq : (box14882_11_gram25_run0.bind (run row14882Orientation.signs 31 0x107371a2a762a281a861a89072b970b961a9a1b4a0b4807390b2ba92a892b972a1726172a762a062b132b032603240b1a28192b072b970b996b7b297b097)) = box14882_11_gram25_run32 := by decide +kernel

private theorem box14882_11_gram25_run : box14882_11_gram24_left.bind (run row14882Orientation.signs 63 0x107371a2a762a281a861a89072b970b961a9a1b4a0b4807390b2ba92a892b972a1726172a762a062b132b032603240b1a28192b072b970b996b7b297b097a1b4ba92a892b972637292b072b9b297b0979273b972b632b132b032b02172b9b297b387927372b9b897b9726372b132b2739273b37272b3b273827392312130) = box14882_11_gram25_run32 :=
  run_from_eq row14882Orientation.signs 32 31 0x107371a2a762a281a861a89072b970b961a9a1b4a0b4807390b2ba92a892b972a1726172a762a062b132b032603240b1a28192b072b970b996b7b297b097a1b4ba92a892b972637292b072b9b297b0979273b972b632b132b032b02172b9b297b387927372b9b897b9726372b132b2739273b37272b3b273827392312130 box14882_11_gram25_run0_eq (box14882_11_gram25_run32_eq)

def box14882_11_gram25 : Tree 12 := .close 63 0x107371a2a762a281a861a89072b970b961a9a1b4a0b4807390b2ba92a892b972a1726172a762a062b132b032603240b1a28192b072b970b996b7b297b097a1b4ba92a892b972637292b072b9b297b0979273b972b632b132b032b02172b9b297b387927372b9b897b9726372b132b2739273b37272b3b273827392312130
private theorem box14882_11_gram25_checked : box14882_11_gram25.checkToFrom row14882Orientation.signs (fun _ => false) box14882_11_gram24_left = true :=
  Tree.checkToFrom_close_eq box14882_11_gram25_run (by decide +kernel)

private def box14882_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box14882_11_gram24_right.bind (run row14882Orientation.signs 11 0xb92092b7b297b097b972b032b2719271b02172302130))).map Grid.toRows)
private def box14882_11_gram26_run0 : Option (Grid 12) := box14882_11_gram26_run0Rows.map Grid.ofRows
private theorem box14882_11_gram26_run0_eq : (box14882_11_gram24_right.bind (run row14882Orientation.signs 11 0xb92092b7b297b097b972b032b2719271b02172302130)) = box14882_11_gram26_run0 := by decide +kernel

private theorem box14882_11_gram26_run : box14882_11_gram24_right.bind (run row14882Orientation.signs 11 0xb92092b7b297b097b972b032b2719271b02172302130) = box14882_11_gram26_run0 :=
  box14882_11_gram26_run0_eq

def box14882_11_gram26 : Tree 12 := .close 11 0xb92092b7b297b097b972b032b2719271b02172302130
private theorem box14882_11_gram26_checked : box14882_11_gram26.checkToFrom row14882Orientation.signs (fun _ => false) box14882_11_gram24_right = true :=
  Tree.checkToFrom_close_eq box14882_11_gram26_run (by decide +kernel)

def box14882_11_gram24 : Tree 12 := .split 15 0x615221303210518775b37521213092b732b7b987b387b187a2766582b872 2 3 (85501216443435) box14882_11_gram25 box14882_11_gram26
private theorem box14882_11_gram24_checked : box14882_11_gram24.checkToFrom row14882Orientation.signs (fun _ => false) box14882_11_gram0_right = true :=
  Tree.checkToFrom_split_eq box14882_11_gram24_run box14882_11_gram24_left_eq box14882_11_gram24_right_eq box14882_11_gram25_checked box14882_11_gram26_checked

def box14882_11_gram0 : Tree 12 := .split 6 0x32106397a28692865183b973 2 7 (115052523533644) box14882_11_gram1 box14882_11_gram24
private theorem box14882_11_gram0_checked : box14882_11_gram0.checkToFrom row14882Orientation.signs (fun _ => false) box14882_11_start = true :=
  Tree.checkToFrom_split_eq box14882_11_gram0_run box14882_11_gram0_left_eq box14882_11_gram0_right_eq box14882_11_gram1_checked box14882_11_gram24_checked

def box14882_11 : CoherenceTree 12 := .box box14882_11_gram0

theorem box14882_11_checked : box14882_11.withAngles row14882Pattern row14882Orientation.signs row14882Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row14882Pattern) (s := row14882Orientation.signs) (cuts := row14882Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box14882_11_gram0)
    box14882_11_start_eq box14882_11_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
