module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12587Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part33.Row12587Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12587 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12587_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12587Pattern row12587Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box12587_5_start : Option (Grid 12) := box12587_5_startRows.map Grid.ofRows
private theorem box12587_5_start_eq : (some (angleStart row12587Pattern row12587Cuts (205635062673177, 206004498580110))) = box12587_5_start := by decide +kernel

private def box12587_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_5_start.bind (run row12587Orientation.signs 14 0x40313240439842a59843914365a2403132104398a265984343812130))).map Grid.toRows)
private def box12587_5_gram0_run0 : Option (Grid 12) := box12587_5_gram0_run0Rows.map Grid.ofRows
private theorem box12587_5_gram0_run0_eq : (box12587_5_start.bind (run row12587Orientation.signs 14 0x40313240439842a59843914365a2403132104398a265984343812130)) = box12587_5_gram0_run0 := by decide +kernel

private theorem box12587_5_gram0_run : box12587_5_start.bind (run row12587Orientation.signs 14 0x40313240439842a59843914365a2403132104398a265984343812130) = box12587_5_gram0_run0 :=
  box12587_5_gram0_run0_eq

private def box12587_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_5_gram0_run0 0 0 3 10 (-116895269938491) false).map Grid.toRows)
private def box12587_5_gram0_left : Option (Grid 12) := box12587_5_gram0_leftRows.map Grid.ofRows
private theorem box12587_5_gram0_left_eq : splitChild? row12587Orientation.signs box12587_5_gram0_run0 0 0 3 10 (-116895269938491) false = box12587_5_gram0_left := by decide +kernel

private def box12587_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_5_gram0_run0 0 0 3 10 (-116895269938491) true).map Grid.toRows)
private def box12587_5_gram0_right : Option (Grid 12) := box12587_5_gram0_rightRows.map Grid.ofRows
private theorem box12587_5_gram0_right_eq : splitChild? row12587Orientation.signs box12587_5_gram0_run0 0 0 3 10 (-116895269938491) true = box12587_5_gram0_right := by decide +kernel

private theorem box12587_5_gram1_run : box12587_5_gram0_left.bind (run row12587Orientation.signs 0 0x0) = box12587_5_gram0_left :=
  run_from_zero row12587Orientation.signs 0 box12587_5_gram0_left

private def box12587_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_5_gram0_left 0 0 3 10 (-161449884259301) false).map Grid.toRows)
private def box12587_5_gram1_left : Option (Grid 12) := box12587_5_gram1_leftRows.map Grid.ofRows
private theorem box12587_5_gram1_left_eq : splitChild? row12587Orientation.signs box12587_5_gram0_left 0 0 3 10 (-161449884259301) false = box12587_5_gram1_left := by decide +kernel

private def box12587_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_5_gram0_left 0 0 3 10 (-161449884259301) true).map Grid.toRows)
private def box12587_5_gram1_right : Option (Grid 12) := box12587_5_gram1_rightRows.map Grid.ofRows
private theorem box12587_5_gram1_right_eq : splitChild? row12587Orientation.signs box12587_5_gram0_left 0 0 3 10 (-161449884259301) true = box12587_5_gram1_right := by decide +kernel

private def box12587_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_5_gram1_left.bind (run row12587Orientation.signs 6 0xa2656597817396ba87a3a943))).map Grid.toRows)
private def box12587_5_gram2_run0 : Option (Grid 12) := box12587_5_gram2_run0Rows.map Grid.ofRows
private theorem box12587_5_gram2_run0_eq : (box12587_5_gram1_left.bind (run row12587Orientation.signs 6 0xa2656597817396ba87a3a943)) = box12587_5_gram2_run0 := by decide +kernel

private theorem box12587_5_gram2_run : box12587_5_gram1_left.bind (run row12587Orientation.signs 6 0xa2656597817396ba87a3a943) = box12587_5_gram2_run0 :=
  box12587_5_gram2_run0_eq

private def box12587_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_5_gram2_run0 0 0 3 4 (46829075464086) false).map Grid.toRows)
private def box12587_5_gram2_left : Option (Grid 12) := box12587_5_gram2_leftRows.map Grid.ofRows
private theorem box12587_5_gram2_left_eq : splitChild? row12587Orientation.signs box12587_5_gram2_run0 0 0 3 4 (46829075464086) false = box12587_5_gram2_left := by decide +kernel

private def box12587_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_5_gram2_run0 0 0 3 4 (46829075464086) true).map Grid.toRows)
private def box12587_5_gram2_right : Option (Grid 12) := box12587_5_gram2_rightRows.map Grid.ofRows
private theorem box12587_5_gram2_right_eq : splitChild? row12587Orientation.signs box12587_5_gram2_run0 0 0 3 4 (46829075464086) true = box12587_5_gram2_right := by decide +kernel

private def box12587_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_5_gram2_left.bind (run row12587Orientation.signs 19 0x61527081213064a542a5a26565a287a13240b39861a742a5a265519471839143814365a24031))).map Grid.toRows)
private def box12587_5_gram3_run0 : Option (Grid 12) := box12587_5_gram3_run0Rows.map Grid.ofRows
private theorem box12587_5_gram3_run0_eq : (box12587_5_gram2_left.bind (run row12587Orientation.signs 19 0x61527081213064a542a5a26565a287a13240b39861a742a5a265519471839143814365a24031)) = box12587_5_gram3_run0 := by decide +kernel

private theorem box12587_5_gram3_run : box12587_5_gram2_left.bind (run row12587Orientation.signs 19 0x61527081213064a542a5a26565a287a13240b39861a742a5a265519471839143814365a24031) = box12587_5_gram3_run0 :=
  box12587_5_gram3_run0_eq

private def box12587_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_5_gram3_run0 0 0 3 10 (-183727191419706) false).map Grid.toRows)
private def box12587_5_gram3_left : Option (Grid 12) := box12587_5_gram3_leftRows.map Grid.ofRows
private theorem box12587_5_gram3_left_eq : splitChild? row12587Orientation.signs box12587_5_gram3_run0 0 0 3 10 (-183727191419706) false = box12587_5_gram3_left := by decide +kernel

private def box12587_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_5_gram3_run0 0 0 3 10 (-183727191419706) true).map Grid.toRows)
private def box12587_5_gram3_right : Option (Grid 12) := box12587_5_gram3_rightRows.map Grid.ofRows
private theorem box12587_5_gram3_right_eq : splitChild? row12587Orientation.signs box12587_5_gram3_run0 0 0 3 10 (-183727191419706) true = box12587_5_gram3_right := by decide +kernel

private def box12587_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_5_gram3_left.bind (run row12587Orientation.signs 1 0xa031))).map Grid.toRows)
private def box12587_5_gram4_run0 : Option (Grid 12) := box12587_5_gram4_run0Rows.map Grid.ofRows
private theorem box12587_5_gram4_run0_eq : (box12587_5_gram3_left.bind (run row12587Orientation.signs 1 0xa031)) = box12587_5_gram4_run0 := by decide +kernel

private theorem box12587_5_gram4_run : box12587_5_gram3_left.bind (run row12587Orientation.signs 1 0xa031) = box12587_5_gram4_run0 :=
  box12587_5_gram4_run0_eq

def box12587_5_gram4 : Tree 12 := .close 1 0xa031
private theorem box12587_5_gram4_checked : box12587_5_gram4.checkToFrom row12587Orientation.signs (fun _ => false) box12587_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box12587_5_gram4_run (by decide +kernel)

private def box12587_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_5_gram3_right.bind (run row12587Orientation.signs 29 0xa376a6946394a954649396439543536263a1a67161a06430632064b993a7b493a9837183a073605260a17081324093a750a487a340a3a073a043))).map Grid.toRows)
private def box12587_5_gram5_run0 : Option (Grid 12) := box12587_5_gram5_run0Rows.map Grid.ofRows
private theorem box12587_5_gram5_run0_eq : (box12587_5_gram3_right.bind (run row12587Orientation.signs 29 0xa376a6946394a954649396439543536263a1a67161a06430632064b993a7b493a9837183a073605260a17081324093a750a487a340a3a073a043)) = box12587_5_gram5_run0 := by decide +kernel

private theorem box12587_5_gram5_run : box12587_5_gram3_right.bind (run row12587Orientation.signs 29 0xa376a6946394a954649396439543536263a1a67161a06430632064b993a7b493a9837183a073605260a17081324093a750a487a340a3a073a043) = box12587_5_gram5_run0 :=
  box12587_5_gram5_run0_eq

def box12587_5_gram5 : Tree 12 := .close 29 0xa376a6946394a954649396439543536263a1a67161a06430632064b993a7b493a9837183a073605260a17081324093a750a487a340a3a073a043
private theorem box12587_5_gram5_checked : box12587_5_gram5.checkToFrom row12587Orientation.signs (fun _ => false) box12587_5_gram3_right = true :=
  Tree.checkToFrom_close_eq box12587_5_gram5_run (by decide +kernel)

def box12587_5_gram3 : Tree 12 := .split 19 0x61527081213064a542a5a26565a287a13240b39861a742a5a265519471839143814365a24031 3 10 (-183727191419706) box12587_5_gram4 box12587_5_gram5
private theorem box12587_5_gram3_checked : box12587_5_gram3.checkToFrom row12587Orientation.signs (fun _ => false) box12587_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box12587_5_gram3_run box12587_5_gram3_left_eq box12587_5_gram3_right_eq box12587_5_gram4_checked box12587_5_gram5_checked

private def box12587_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_5_gram2_right.bind (run row12587Orientation.signs 1 0xa043))).map Grid.toRows)
private def box12587_5_gram6_run0 : Option (Grid 12) := box12587_5_gram6_run0Rows.map Grid.ofRows
private theorem box12587_5_gram6_run0_eq : (box12587_5_gram2_right.bind (run row12587Orientation.signs 1 0xa043)) = box12587_5_gram6_run0 := by decide +kernel

private theorem box12587_5_gram6_run : box12587_5_gram2_right.bind (run row12587Orientation.signs 1 0xa043) = box12587_5_gram6_run0 :=
  box12587_5_gram6_run0_eq

def box12587_5_gram6 : Tree 12 := .close 1 0xa043
private theorem box12587_5_gram6_checked : box12587_5_gram6.checkToFrom row12587Orientation.signs (fun _ => false) box12587_5_gram2_right = true :=
  Tree.checkToFrom_close_eq box12587_5_gram6_run (by decide +kernel)

def box12587_5_gram2 : Tree 12 := .split 6 0xa2656597817396ba87a3a943 3 4 (46829075464086) box12587_5_gram3 box12587_5_gram6
private theorem box12587_5_gram2_checked : box12587_5_gram2.checkToFrom row12587Orientation.signs (fun _ => false) box12587_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box12587_5_gram2_run box12587_5_gram2_left_eq box12587_5_gram2_right_eq box12587_5_gram3_checked box12587_5_gram6_checked

private theorem box12587_5_gram7_run : box12587_5_gram1_right.bind (run row12587Orientation.signs 0 0x0) = box12587_5_gram1_right :=
  run_from_zero row12587Orientation.signs 0 box12587_5_gram1_right

private def box12587_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_5_gram1_right 0 0 3 4 (62301855487219) false).map Grid.toRows)
private def box12587_5_gram7_left : Option (Grid 12) := box12587_5_gram7_leftRows.map Grid.ofRows
private theorem box12587_5_gram7_left_eq : splitChild? row12587Orientation.signs box12587_5_gram1_right 0 0 3 4 (62301855487219) false = box12587_5_gram7_left := by decide +kernel

private def box12587_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_5_gram1_right 0 0 3 4 (62301855487219) true).map Grid.toRows)
private def box12587_5_gram7_right : Option (Grid 12) := box12587_5_gram7_rightRows.map Grid.ofRows
private theorem box12587_5_gram7_right_eq : splitChild? row12587Orientation.signs box12587_5_gram1_right 0 0 3 4 (62301855487219) true = box12587_5_gram7_right := by decide +kernel

private def box12587_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_5_gram7_left.bind (run row12587Orientation.signs 9 0x21303240b398908498438143a04190414031))).map Grid.toRows)
private def box12587_5_gram8_run0 : Option (Grid 12) := box12587_5_gram8_run0Rows.map Grid.ofRows
private theorem box12587_5_gram8_run0_eq : (box12587_5_gram7_left.bind (run row12587Orientation.signs 9 0x21303240b398908498438143a04190414031)) = box12587_5_gram8_run0 := by decide +kernel

private theorem box12587_5_gram8_run : box12587_5_gram7_left.bind (run row12587Orientation.signs 9 0x21303240b398908498438143a04190414031) = box12587_5_gram8_run0 :=
  box12587_5_gram8_run0_eq

private def box12587_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_5_gram8_run0 0 0 3 10 (-139172577098896) false).map Grid.toRows)
private def box12587_5_gram8_left : Option (Grid 12) := box12587_5_gram8_leftRows.map Grid.ofRows
private theorem box12587_5_gram8_left_eq : splitChild? row12587Orientation.signs box12587_5_gram8_run0 0 0 3 10 (-139172577098896) false = box12587_5_gram8_left := by decide +kernel

private def box12587_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12587Orientation.signs box12587_5_gram8_run0 0 0 3 10 (-139172577098896) true).map Grid.toRows)
private def box12587_5_gram8_right : Option (Grid 12) := box12587_5_gram8_rightRows.map Grid.ofRows
private theorem box12587_5_gram8_right_eq : splitChild? row12587Orientation.signs box12587_5_gram8_run0 0 0 3 10 (-139172577098896) true = box12587_5_gram8_right := by decide +kernel

private def box12587_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_5_gram8_left.bind (run row12587Orientation.signs 32 0x863186a061a0634064b963a761a7a69740a664a5a0545062605296a160a161a064b9659796a160a1612050a4a073605261a7659795a450a4b493a0937093a9837183a07391439043708196ba93a787a3a943))).map Grid.toRows)
private def box12587_5_gram9_run0 : Option (Grid 12) := box12587_5_gram9_run0Rows.map Grid.ofRows
private theorem box12587_5_gram9_run0_eq : (box12587_5_gram8_left.bind (run row12587Orientation.signs 32 0x863186a061a0634064b963a761a7a69740a664a5a0545062605296a160a161a064b9659796a160a1612050a4a073605261a7659795a450a4b493a0937093a9837183a07391439043708196ba93a787a3a943)) = box12587_5_gram9_run0 := by decide +kernel

private def box12587_5_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_5_gram9_run0.bind (run row12587Orientation.signs 9 0x863186a061a0634064b963a761a7a69740a6))).map Grid.toRows)
private def box12587_5_gram9_run32 : Option (Grid 12) := box12587_5_gram9_run32Rows.map Grid.ofRows
private theorem box12587_5_gram9_run32_eq : (box12587_5_gram9_run0.bind (run row12587Orientation.signs 9 0x863186a061a0634064b963a761a7a69740a6)) = box12587_5_gram9_run32 := by decide +kernel

private theorem box12587_5_gram9_run : box12587_5_gram8_left.bind (run row12587Orientation.signs 41 0x863186a061a0634064b963a761a7a69740a664a5a0545062605296a160a161a064b9659796a160a1612050a4a073605261a7659795a450a4b493a0937093a9837183a07391439043708196ba93a787a3a943) = box12587_5_gram9_run32 :=
  run_from_eq row12587Orientation.signs 32 9 0x863186a061a0634064b963a761a7a69740a664a5a0545062605296a160a161a064b9659796a160a1612050a4a073605261a7659795a450a4b493a0937093a9837183a07391439043708196ba93a787a3a943 box12587_5_gram9_run0_eq (box12587_5_gram9_run32_eq)

def box12587_5_gram9 : Tree 12 := .close 41 0x863186a061a0634064b963a761a7a69740a664a5a0545062605296a160a161a064b9659796a160a1612050a4a073605261a7659795a450a4b493a0937093a9837183a07391439043708196ba93a787a3a943
private theorem box12587_5_gram9_checked : box12587_5_gram9.checkToFrom row12587Orientation.signs (fun _ => false) box12587_5_gram8_left = true :=
  Tree.checkToFrom_close_eq box12587_5_gram9_run (by decide +kernel)

private def box12587_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_5_gram8_right.bind (run row12587Orientation.signs 21 0x2063604363526052324053a8649764a542a5a26550a474838573a0735362708163a853a86597968787a3))).map Grid.toRows)
private def box12587_5_gram10_run0 : Option (Grid 12) := box12587_5_gram10_run0Rows.map Grid.ofRows
private theorem box12587_5_gram10_run0_eq : (box12587_5_gram8_right.bind (run row12587Orientation.signs 21 0x2063604363526052324053a8649764a542a5a26550a474838573a0735362708163a853a86597968787a3)) = box12587_5_gram10_run0 := by decide +kernel

private theorem box12587_5_gram10_run : box12587_5_gram8_right.bind (run row12587Orientation.signs 21 0x2063604363526052324053a8649764a542a5a26550a474838573a0735362708163a853a86597968787a3) = box12587_5_gram10_run0 :=
  box12587_5_gram10_run0_eq

def box12587_5_gram10 : Tree 12 := .close 21 0x2063604363526052324053a8649764a542a5a26550a474838573a0735362708163a853a86597968787a3
private theorem box12587_5_gram10_checked : box12587_5_gram10.checkToFrom row12587Orientation.signs (fun _ => false) box12587_5_gram8_right = true :=
  Tree.checkToFrom_close_eq box12587_5_gram10_run (by decide +kernel)

def box12587_5_gram8 : Tree 12 := .split 9 0x21303240b398908498438143a04190414031 3 10 (-139172577098896) box12587_5_gram9 box12587_5_gram10
private theorem box12587_5_gram8_checked : box12587_5_gram8.checkToFrom row12587Orientation.signs (fun _ => false) box12587_5_gram7_left = true :=
  Tree.checkToFrom_split_eq box12587_5_gram8_run box12587_5_gram8_left_eq box12587_5_gram8_right_eq box12587_5_gram9_checked box12587_5_gram10_checked

private def box12587_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_5_gram7_right.bind (run row12587Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12587_5_gram11_run0 : Option (Grid 12) := box12587_5_gram11_run0Rows.map Grid.ofRows
private theorem box12587_5_gram11_run0_eq : (box12587_5_gram7_right.bind (run row12587Orientation.signs 2 0x43204031)) = box12587_5_gram11_run0 := by decide +kernel

private theorem box12587_5_gram11_run : box12587_5_gram7_right.bind (run row12587Orientation.signs 2 0x43204031) = box12587_5_gram11_run0 :=
  box12587_5_gram11_run0_eq

def box12587_5_gram11 : Tree 12 := .close 2 0x43204031
private theorem box12587_5_gram11_checked : box12587_5_gram11.checkToFrom row12587Orientation.signs (fun _ => false) box12587_5_gram7_right = true :=
  Tree.checkToFrom_close_eq box12587_5_gram11_run (by decide +kernel)

def box12587_5_gram7 : Tree 12 := .split 0 0x0 3 4 (62301855487219) box12587_5_gram8 box12587_5_gram11
private theorem box12587_5_gram7_checked : box12587_5_gram7.checkToFrom row12587Orientation.signs (fun _ => false) box12587_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box12587_5_gram7_run box12587_5_gram7_left_eq box12587_5_gram7_right_eq box12587_5_gram8_checked box12587_5_gram11_checked

def box12587_5_gram1 : Tree 12 := .split 0 0x0 3 10 (-161449884259301) box12587_5_gram2 box12587_5_gram7
private theorem box12587_5_gram1_checked : box12587_5_gram1.checkToFrom row12587Orientation.signs (fun _ => false) box12587_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box12587_5_gram1_run box12587_5_gram1_left_eq box12587_5_gram1_right_eq box12587_5_gram2_checked box12587_5_gram7_checked

private def box12587_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12587_5_gram0_right.bind (run row12587Orientation.signs 27 0xa95495a3a953954353626352324053a953a8a398439898a7659742a5a26595a496a38573a953536263a863a753a76597968787a3a983))).map Grid.toRows)
private def box12587_5_gram12_run0 : Option (Grid 12) := box12587_5_gram12_run0Rows.map Grid.ofRows
private theorem box12587_5_gram12_run0_eq : (box12587_5_gram0_right.bind (run row12587Orientation.signs 27 0xa95495a3a953954353626352324053a953a8a398439898a7659742a5a26595a496a38573a953536263a863a753a76597968787a3a983)) = box12587_5_gram12_run0 := by decide +kernel

private theorem box12587_5_gram12_run : box12587_5_gram0_right.bind (run row12587Orientation.signs 27 0xa95495a3a953954353626352324053a953a8a398439898a7659742a5a26595a496a38573a953536263a863a753a76597968787a3a983) = box12587_5_gram12_run0 :=
  box12587_5_gram12_run0_eq

def box12587_5_gram12 : Tree 12 := .close 27 0xa95495a3a953954353626352324053a953a8a398439898a7659742a5a26595a496a38573a953536263a863a753a76597968787a3a983
private theorem box12587_5_gram12_checked : box12587_5_gram12.checkToFrom row12587Orientation.signs (fun _ => false) box12587_5_gram0_right = true :=
  Tree.checkToFrom_close_eq box12587_5_gram12_run (by decide +kernel)

def box12587_5_gram0 : Tree 12 := .split 14 0x40313240439842a59843914365a2403132104398a265984343812130 3 10 (-116895269938491) box12587_5_gram1 box12587_5_gram12
private theorem box12587_5_gram0_checked : box12587_5_gram0.checkToFrom row12587Orientation.signs (fun _ => false) box12587_5_start = true :=
  Tree.checkToFrom_split_eq box12587_5_gram0_run box12587_5_gram0_left_eq box12587_5_gram0_right_eq box12587_5_gram1_checked box12587_5_gram12_checked

def box12587_5 : CoherenceTree 12 := .box box12587_5_gram0

theorem box12587_5_checked : box12587_5.withAngles row12587Pattern row12587Orientation.signs row12587Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12587Pattern) (s := row12587Orientation.signs) (cuts := row12587Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box12587_5_gram0)
    box12587_5_start_eq box12587_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
