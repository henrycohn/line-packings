module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12272Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12272Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12272 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12272_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12272Pattern row12272Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box12272_2_start : Option (Grid 12) := box12272_2_startRows.map Grid.ofRows
private theorem box12272_2_start_eq : (some (angleStart row12272Pattern row12272Cuts (204526754952379, 204896190859312))) = box12272_2_start := by decide +kernel

private def box12272_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_2_start.bind (run row12272Orientation.signs 11 0x9041213091a4a1943210a2b591a4a194a04140312130))).map Grid.toRows)
private def box12272_2_gram0_run0 : Option (Grid 12) := box12272_2_gram0_run0Rows.map Grid.ofRows
private theorem box12272_2_gram0_run0_eq : (box12272_2_start.bind (run row12272Orientation.signs 11 0x9041213091a4a1943210a2b591a4a194a04140312130)) = box12272_2_gram0_run0 := by decide +kernel

private theorem box12272_2_gram0_run : box12272_2_start.bind (run row12272Orientation.signs 11 0x9041213091a4a1943210a2b591a4a194a04140312130) = box12272_2_gram0_run0 :=
  box12272_2_gram0_run0_eq

private def box12272_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_2_gram0_run0 0 0 0 9 (-29866629924487) false).map Grid.toRows)
private def box12272_2_gram0_left : Option (Grid 12) := box12272_2_gram0_leftRows.map Grid.ofRows
private theorem box12272_2_gram0_left_eq : splitChild? row12272Orientation.signs box12272_2_gram0_run0 0 0 0 9 (-29866629924487) false = box12272_2_gram0_left := by decide +kernel

private def box12272_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_2_gram0_run0 0 0 0 9 (-29866629924487) true).map Grid.toRows)
private def box12272_2_gram0_right : Option (Grid 12) := box12272_2_gram0_rightRows.map Grid.ofRows
private theorem box12272_2_gram0_right_eq : splitChild? row12272Orientation.signs box12272_2_gram0_run0 0 0 0 9 (-29866629924487) true = box12272_2_gram0_right := by decide +kernel

private theorem box12272_2_gram1_run : box12272_2_gram0_left.bind (run row12272Orientation.signs 0 0x0) = box12272_2_gram0_left :=
  run_from_zero row12272Orientation.signs 0 box12272_2_gram0_left

private def box12272_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_2_gram0_left 0 0 0 9 (-117122592488720) false).map Grid.toRows)
private def box12272_2_gram1_left : Option (Grid 12) := box12272_2_gram1_leftRows.map Grid.ofRows
private theorem box12272_2_gram1_left_eq : splitChild? row12272Orientation.signs box12272_2_gram0_left 0 0 0 9 (-117122592488720) false = box12272_2_gram1_left := by decide +kernel

private def box12272_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_2_gram0_left 0 0 0 9 (-117122592488720) true).map Grid.toRows)
private def box12272_2_gram1_right : Option (Grid 12) := box12272_2_gram1_rightRows.map Grid.ofRows
private theorem box12272_2_gram1_right_eq : splitChild? row12272Orientation.signs box12272_2_gram0_left 0 0 0 9 (-117122592488720) true = box12272_2_gram1_right := by decide +kernel

private theorem box12272_2_gram2_run : box12272_2_gram1_left.bind (run row12272Orientation.signs 0 0x0) = box12272_2_gram1_left :=
  run_from_zero row12272Orientation.signs 0 box12272_2_gram1_left

private def box12272_2_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_2_gram1_left 0 0 1 9 (82651442371114) false).map Grid.toRows)
private def box12272_2_gram2_left : Option (Grid 12) := box12272_2_gram2_leftRows.map Grid.ofRows
private theorem box12272_2_gram2_left_eq : splitChild? row12272Orientation.signs box12272_2_gram1_left 0 0 1 9 (82651442371114) false = box12272_2_gram2_left := by decide +kernel

private def box12272_2_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_2_gram1_left 0 0 1 9 (82651442371114) true).map Grid.toRows)
private def box12272_2_gram2_right : Option (Grid 12) := box12272_2_gram2_rightRows.map Grid.ofRows
private theorem box12272_2_gram2_right_eq : splitChild? row12272Orientation.signs box12272_2_gram1_left 0 0 1 9 (82651442371114) true = box12272_2_gram2_right := by decide +kernel

private def box12272_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_2_gram2_left.bind (run row12272Orientation.signs 2 0x61949310))).map Grid.toRows)
private def box12272_2_gram3_run0 : Option (Grid 12) := box12272_2_gram3_run0Rows.map Grid.ofRows
private theorem box12272_2_gram3_run0_eq : (box12272_2_gram2_left.bind (run row12272Orientation.signs 2 0x61949310)) = box12272_2_gram3_run0 := by decide +kernel

private theorem box12272_2_gram3_run : box12272_2_gram2_left.bind (run row12272Orientation.signs 2 0x61949310) = box12272_2_gram3_run0 :=
  box12272_2_gram3_run0_eq

private def box12272_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_2_gram3_run0 0 0 1 2 (82651442371114) false).map Grid.toRows)
private def box12272_2_gram3_left : Option (Grid 12) := box12272_2_gram3_leftRows.map Grid.ofRows
private theorem box12272_2_gram3_left_eq : splitChild? row12272Orientation.signs box12272_2_gram3_run0 0 0 1 2 (82651442371114) false = box12272_2_gram3_left := by decide +kernel

private def box12272_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_2_gram3_run0 0 0 1 2 (82651442371114) true).map Grid.toRows)
private def box12272_2_gram3_right : Option (Grid 12) := box12272_2_gram3_rightRows.map Grid.ofRows
private theorem box12272_2_gram3_right_eq : splitChild? row12272Orientation.signs box12272_2_gram3_run0 0 0 1 2 (82651442371114) true = box12272_2_gram3_right := by decide +kernel

private def box12272_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_2_gram3_left.bind (run row12272Orientation.signs 2 0x61203210))).map Grid.toRows)
private def box12272_2_gram4_run0 : Option (Grid 12) := box12272_2_gram4_run0Rows.map Grid.ofRows
private theorem box12272_2_gram4_run0_eq : (box12272_2_gram3_left.bind (run row12272Orientation.signs 2 0x61203210)) = box12272_2_gram4_run0 := by decide +kernel

private theorem box12272_2_gram4_run : box12272_2_gram3_left.bind (run row12272Orientation.signs 2 0x61203210) = box12272_2_gram4_run0 :=
  box12272_2_gram4_run0_eq

private def box12272_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_2_gram4_run0 0 0 1 9 (49202486147500) false).map Grid.toRows)
private def box12272_2_gram4_left : Option (Grid 12) := box12272_2_gram4_leftRows.map Grid.ofRows
private theorem box12272_2_gram4_left_eq : splitChild? row12272Orientation.signs box12272_2_gram4_run0 0 0 1 9 (49202486147500) false = box12272_2_gram4_left := by decide +kernel

private def box12272_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_2_gram4_run0 0 0 1 9 (49202486147500) true).map Grid.toRows)
private def box12272_2_gram4_right : Option (Grid 12) := box12272_2_gram4_rightRows.map Grid.ofRows
private theorem box12272_2_gram4_right_eq : splitChild? row12272Orientation.signs box12272_2_gram4_run0 0 0 1 9 (49202486147500) true = box12272_2_gram4_right := by decide +kernel

private def box12272_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_2_gram4_left.bind (run row12272Orientation.signs 21 0x321021966192329192717261934143107296927140314310729692714031729661944391927197319231))).map Grid.toRows)
private def box12272_2_gram5_run0 : Option (Grid 12) := box12272_2_gram5_run0Rows.map Grid.ofRows
private theorem box12272_2_gram5_run0_eq : (box12272_2_gram4_left.bind (run row12272Orientation.signs 21 0x321021966192329192717261934143107296927140314310729692714031729661944391927197319231)) = box12272_2_gram5_run0 := by decide +kernel

private theorem box12272_2_gram5_run : box12272_2_gram4_left.bind (run row12272Orientation.signs 21 0x321021966192329192717261934143107296927140314310729692714031729661944391927197319231) = box12272_2_gram5_run0 :=
  box12272_2_gram5_run0_eq

def box12272_2_gram5 : Tree 12 := .close 21 0x321021966192329192717261934143107296927140314310729692714031729661944391927197319231
private theorem box12272_2_gram5_checked : box12272_2_gram5.checkToFrom row12272Orientation.signs (fun _ => false) box12272_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box12272_2_gram5_run (by decide +kernel)

private def box12272_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_2_gram4_right.bind (run row12272Orientation.signs 18 0x917397a1a791a7219721726161a97296a693a293a39192319310a394a194439190319310))).map Grid.toRows)
private def box12272_2_gram6_run0 : Option (Grid 12) := box12272_2_gram6_run0Rows.map Grid.ofRows
private theorem box12272_2_gram6_run0_eq : (box12272_2_gram4_right.bind (run row12272Orientation.signs 18 0x917397a1a791a7219721726161a97296a693a293a39192319310a394a194439190319310)) = box12272_2_gram6_run0 := by decide +kernel

private theorem box12272_2_gram6_run : box12272_2_gram4_right.bind (run row12272Orientation.signs 18 0x917397a1a791a7219721726161a97296a693a293a39192319310a394a194439190319310) = box12272_2_gram6_run0 :=
  box12272_2_gram6_run0_eq

def box12272_2_gram6 : Tree 12 := .close 18 0x917397a1a791a7219721726161a97296a693a293a39192319310a394a194439190319310
private theorem box12272_2_gram6_checked : box12272_2_gram6.checkToFrom row12272Orientation.signs (fun _ => false) box12272_2_gram4_right = true :=
  Tree.checkToFrom_close_eq box12272_2_gram6_run (by decide +kernel)

def box12272_2_gram4 : Tree 12 := .split 2 0x61203210 1 9 (49202486147500) box12272_2_gram5 box12272_2_gram6
private theorem box12272_2_gram4_checked : box12272_2_gram4.checkToFrom row12272Orientation.signs (fun _ => false) box12272_2_gram3_left = true :=
  Tree.checkToFrom_split_eq box12272_2_gram4_run box12272_2_gram4_left_eq box12272_2_gram4_right_eq box12272_2_gram5_checked box12272_2_gram6_checked

private def box12272_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_2_gram3_right.bind (run row12272Orientation.signs 5 0x90626032923121303210))).map Grid.toRows)
private def box12272_2_gram7_run0 : Option (Grid 12) := box12272_2_gram7_run0Rows.map Grid.ofRows
private theorem box12272_2_gram7_run0_eq : (box12272_2_gram3_right.bind (run row12272Orientation.signs 5 0x90626032923121303210)) = box12272_2_gram7_run0 := by decide +kernel

private theorem box12272_2_gram7_run : box12272_2_gram3_right.bind (run row12272Orientation.signs 5 0x90626032923121303210) = box12272_2_gram7_run0 :=
  box12272_2_gram7_run0_eq

def box12272_2_gram7 : Tree 12 := .close 5 0x90626032923121303210
private theorem box12272_2_gram7_checked : box12272_2_gram7.checkToFrom row12272Orientation.signs (fun _ => false) box12272_2_gram3_right = true :=
  Tree.checkToFrom_close_eq box12272_2_gram7_run (by decide +kernel)

def box12272_2_gram3 : Tree 12 := .split 2 0x61949310 1 2 (82651442371114) box12272_2_gram4 box12272_2_gram7
private theorem box12272_2_gram3_checked : box12272_2_gram3.checkToFrom row12272Orientation.signs (fun _ => false) box12272_2_gram2_left = true :=
  Tree.checkToFrom_split_eq box12272_2_gram3_run box12272_2_gram3_left_eq box12272_2_gram3_right_eq box12272_2_gram4_checked box12272_2_gram7_checked

private def box12272_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_2_gram2_right.bind (run row12272Orientation.signs 32 0x316063406130632061a960a9a6716190a194a693a0934093a391439160916371931061a991a46394a194a693a39143919031931091a4a394a19491a4a1946194439190319310))).map Grid.toRows)
private def box12272_2_gram8_run0 : Option (Grid 12) := box12272_2_gram8_run0Rows.map Grid.ofRows
private theorem box12272_2_gram8_run0_eq : (box12272_2_gram2_right.bind (run row12272Orientation.signs 32 0x316063406130632061a960a9a6716190a194a693a0934093a391439160916371931061a991a46394a194a693a39143919031931091a4a394a19491a4a1946194439190319310)) = box12272_2_gram8_run0 := by decide +kernel

private def box12272_2_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_2_gram8_run0.bind (run row12272Orientation.signs 3 0x316063406130))).map Grid.toRows)
private def box12272_2_gram8_run32 : Option (Grid 12) := box12272_2_gram8_run32Rows.map Grid.ofRows
private theorem box12272_2_gram8_run32_eq : (box12272_2_gram8_run0.bind (run row12272Orientation.signs 3 0x316063406130)) = box12272_2_gram8_run32 := by decide +kernel

private theorem box12272_2_gram8_run : box12272_2_gram2_right.bind (run row12272Orientation.signs 35 0x316063406130632061a960a9a6716190a194a693a0934093a391439160916371931061a991a46394a194a693a39143919031931091a4a394a19491a4a1946194439190319310) = box12272_2_gram8_run32 :=
  run_from_eq row12272Orientation.signs 32 3 0x316063406130632061a960a9a6716190a194a693a0934093a391439160916371931061a991a46394a194a693a39143919031931091a4a394a19491a4a1946194439190319310 box12272_2_gram8_run0_eq (box12272_2_gram8_run32_eq)

def box12272_2_gram8 : Tree 12 := .close 35 0x316063406130632061a960a9a6716190a194a693a0934093a391439160916371931061a991a46394a194a693a39143919031931091a4a394a19491a4a1946194439190319310
private theorem box12272_2_gram8_checked : box12272_2_gram8.checkToFrom row12272Orientation.signs (fun _ => false) box12272_2_gram2_right = true :=
  Tree.checkToFrom_close_eq box12272_2_gram8_run (by decide +kernel)

def box12272_2_gram2 : Tree 12 := .split 0 0x0 1 9 (82651442371114) box12272_2_gram3 box12272_2_gram8
private theorem box12272_2_gram2_checked : box12272_2_gram2.checkToFrom row12272Orientation.signs (fun _ => false) box12272_2_gram1_left = true :=
  Tree.checkToFrom_split_eq box12272_2_gram2_run box12272_2_gram2_left_eq box12272_2_gram2_right_eq box12272_2_gram3_checked box12272_2_gram8_checked

private theorem box12272_2_gram9_run : box12272_2_gram1_right.bind (run row12272Orientation.signs 0 0x0) = box12272_2_gram1_right :=
  run_from_zero row12272Orientation.signs 0 box12272_2_gram1_right

private def box12272_2_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_2_gram1_right 0 0 1 9 (82651442371114) false).map Grid.toRows)
private def box12272_2_gram9_left : Option (Grid 12) := box12272_2_gram9_leftRows.map Grid.ofRows
private theorem box12272_2_gram9_left_eq : splitChild? row12272Orientation.signs box12272_2_gram1_right 0 0 1 9 (82651442371114) false = box12272_2_gram9_left := by decide +kernel

private def box12272_2_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_2_gram1_right 0 0 1 9 (82651442371114) true).map Grid.toRows)
private def box12272_2_gram9_right : Option (Grid 12) := box12272_2_gram9_rightRows.map Grid.ofRows
private theorem box12272_2_gram9_right_eq : splitChild? row12272Orientation.signs box12272_2_gram1_right 0 0 1 9 (82651442371114) true = box12272_2_gram9_right := by decide +kernel

private def box12272_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_2_gram9_left.bind (run row12272Orientation.signs 11 0x4031431040314310403143104031a194619443919371))).map Grid.toRows)
private def box12272_2_gram10_run0 : Option (Grid 12) := box12272_2_gram10_run0Rows.map Grid.ofRows
private theorem box12272_2_gram10_run0_eq : (box12272_2_gram9_left.bind (run row12272Orientation.signs 11 0x4031431040314310403143104031a194619443919371)) = box12272_2_gram10_run0 := by decide +kernel

private theorem box12272_2_gram10_run : box12272_2_gram9_left.bind (run row12272Orientation.signs 11 0x4031431040314310403143104031a194619443919371) = box12272_2_gram10_run0 :=
  box12272_2_gram10_run0_eq

private def box12272_2_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_2_gram10_run0 0 0 1 2 (82651442371114) false).map Grid.toRows)
private def box12272_2_gram10_left : Option (Grid 12) := box12272_2_gram10_leftRows.map Grid.ofRows
private theorem box12272_2_gram10_left_eq : splitChild? row12272Orientation.signs box12272_2_gram10_run0 0 0 1 2 (82651442371114) false = box12272_2_gram10_left := by decide +kernel

private def box12272_2_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_2_gram10_run0 0 0 1 2 (82651442371114) true).map Grid.toRows)
private def box12272_2_gram10_right : Option (Grid 12) := box12272_2_gram10_rightRows.map Grid.ofRows
private theorem box12272_2_gram10_right_eq : splitChild? row12272Orientation.signs box12272_2_gram10_run0 0 0 1 2 (82651442371114) true = box12272_2_gram10_right := by decide +kernel

private def box12272_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_2_gram10_left.bind (run row12272Orientation.signs 1 0x6120))).map Grid.toRows)
private def box12272_2_gram11_run0 : Option (Grid 12) := box12272_2_gram11_run0Rows.map Grid.ofRows
private theorem box12272_2_gram11_run0_eq : (box12272_2_gram10_left.bind (run row12272Orientation.signs 1 0x6120)) = box12272_2_gram11_run0 := by decide +kernel

private theorem box12272_2_gram11_run : box12272_2_gram10_left.bind (run row12272Orientation.signs 1 0x6120) = box12272_2_gram11_run0 :=
  box12272_2_gram11_run0_eq

private def box12272_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_2_gram11_run0 0 0 0 9 (-73494611206604) false).map Grid.toRows)
private def box12272_2_gram11_left : Option (Grid 12) := box12272_2_gram11_leftRows.map Grid.ofRows
private theorem box12272_2_gram11_left_eq : splitChild? row12272Orientation.signs box12272_2_gram11_run0 0 0 0 9 (-73494611206604) false = box12272_2_gram11_left := by decide +kernel

private def box12272_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_2_gram11_run0 0 0 0 9 (-73494611206604) true).map Grid.toRows)
private def box12272_2_gram11_right : Option (Grid 12) := box12272_2_gram11_rightRows.map Grid.ofRows
private theorem box12272_2_gram11_right_eq : splitChild? row12272Orientation.signs box12272_2_gram11_run0 0 0 0 9 (-73494611206604) true = box12272_2_gram11_right := by decide +kernel

private theorem box12272_2_gram12_run : box12272_2_gram11_left.bind (run row12272Orientation.signs 0 0x0) = box12272_2_gram11_left :=
  run_from_zero row12272Orientation.signs 0 box12272_2_gram11_left

private def box12272_2_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_2_gram11_left 0 0 1 9 (49202486147500) false).map Grid.toRows)
private def box12272_2_gram12_left : Option (Grid 12) := box12272_2_gram12_leftRows.map Grid.ofRows
private theorem box12272_2_gram12_left_eq : splitChild? row12272Orientation.signs box12272_2_gram11_left 0 0 1 9 (49202486147500) false = box12272_2_gram12_left := by decide +kernel

private def box12272_2_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_2_gram11_left 0 0 1 9 (49202486147500) true).map Grid.toRows)
private def box12272_2_gram12_right : Option (Grid 12) := box12272_2_gram12_rightRows.map Grid.ofRows
private theorem box12272_2_gram12_right_eq : splitChild? row12272Orientation.signs box12272_2_gram11_left 0 0 1 9 (49202486147500) true = box12272_2_gram12_right := by decide +kernel

private def box12272_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_2_gram12_left.bind (run row12272Orientation.signs 5 0x21766194729197319310))).map Grid.toRows)
private def box12272_2_gram13_run0 : Option (Grid 12) := box12272_2_gram13_run0Rows.map Grid.ofRows
private theorem box12272_2_gram13_run0_eq : (box12272_2_gram12_left.bind (run row12272Orientation.signs 5 0x21766194729197319310)) = box12272_2_gram13_run0 := by decide +kernel

private theorem box12272_2_gram13_run : box12272_2_gram12_left.bind (run row12272Orientation.signs 5 0x21766194729197319310) = box12272_2_gram13_run0 :=
  box12272_2_gram13_run0_eq

def box12272_2_gram13 : Tree 12 := .close 5 0x21766194729197319310
private theorem box12272_2_gram13_checked : box12272_2_gram13.checkToFrom row12272Orientation.signs (fun _ => false) box12272_2_gram12_left = true :=
  Tree.checkToFrom_close_eq box12272_2_gram13_run (by decide +kernel)

private def box12272_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_2_gram12_right.bind (run row12272Orientation.signs 2 0xa1949310))).map Grid.toRows)
private def box12272_2_gram14_run0 : Option (Grid 12) := box12272_2_gram14_run0Rows.map Grid.ofRows
private theorem box12272_2_gram14_run0_eq : (box12272_2_gram12_right.bind (run row12272Orientation.signs 2 0xa1949310)) = box12272_2_gram14_run0 := by decide +kernel

private theorem box12272_2_gram14_run : box12272_2_gram12_right.bind (run row12272Orientation.signs 2 0xa1949310) = box12272_2_gram14_run0 :=
  box12272_2_gram14_run0_eq

private def box12272_2_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_2_gram14_run0 0 0 1 2 (49202486147500) false).map Grid.toRows)
private def box12272_2_gram14_left : Option (Grid 12) := box12272_2_gram14_leftRows.map Grid.ofRows
private theorem box12272_2_gram14_left_eq : splitChild? row12272Orientation.signs box12272_2_gram14_run0 0 0 1 2 (49202486147500) false = box12272_2_gram14_left := by decide +kernel

private def box12272_2_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_2_gram14_run0 0 0 1 2 (49202486147500) true).map Grid.toRows)
private def box12272_2_gram14_right : Option (Grid 12) := box12272_2_gram14_rightRows.map Grid.ofRows
private theorem box12272_2_gram14_right_eq : splitChild? row12272Orientation.signs box12272_2_gram14_run0 0 0 1 2 (49202486147500) true = box12272_2_gram14_right := by decide +kernel

private def box12272_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_2_gram14_left.bind (run row12272Orientation.signs 8 0x9741749697a174a1a791973193213210))).map Grid.toRows)
private def box12272_2_gram15_run0 : Option (Grid 12) := box12272_2_gram15_run0Rows.map Grid.ofRows
private theorem box12272_2_gram15_run0_eq : (box12272_2_gram14_left.bind (run row12272Orientation.signs 8 0x9741749697a174a1a791973193213210)) = box12272_2_gram15_run0 := by decide +kernel

private theorem box12272_2_gram15_run : box12272_2_gram14_left.bind (run row12272Orientation.signs 8 0x9741749697a174a1a791973193213210) = box12272_2_gram15_run0 :=
  box12272_2_gram15_run0_eq

def box12272_2_gram15 : Tree 12 := .close 8 0x9741749697a174a1a791973193213210
private theorem box12272_2_gram15_checked : box12272_2_gram15.checkToFrom row12272Orientation.signs (fun _ => false) box12272_2_gram14_left = true :=
  Tree.checkToFrom_close_eq box12272_2_gram15_run (by decide +kernel)

private def box12272_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_2_gram14_right.bind (run row12272Orientation.signs 8 0x90212190912092109062603292313210))).map Grid.toRows)
private def box12272_2_gram16_run0 : Option (Grid 12) := box12272_2_gram16_run0Rows.map Grid.ofRows
private theorem box12272_2_gram16_run0_eq : (box12272_2_gram14_right.bind (run row12272Orientation.signs 8 0x90212190912092109062603292313210)) = box12272_2_gram16_run0 := by decide +kernel

private theorem box12272_2_gram16_run : box12272_2_gram14_right.bind (run row12272Orientation.signs 8 0x90212190912092109062603292313210) = box12272_2_gram16_run0 :=
  box12272_2_gram16_run0_eq

def box12272_2_gram16 : Tree 12 := .close 8 0x90212190912092109062603292313210
private theorem box12272_2_gram16_checked : box12272_2_gram16.checkToFrom row12272Orientation.signs (fun _ => false) box12272_2_gram14_right = true :=
  Tree.checkToFrom_close_eq box12272_2_gram16_run (by decide +kernel)

def box12272_2_gram14 : Tree 12 := .split 2 0xa1949310 1 2 (49202486147500) box12272_2_gram15 box12272_2_gram16
private theorem box12272_2_gram14_checked : box12272_2_gram14.checkToFrom row12272Orientation.signs (fun _ => false) box12272_2_gram12_right = true :=
  Tree.checkToFrom_split_eq box12272_2_gram14_run box12272_2_gram14_left_eq box12272_2_gram14_right_eq box12272_2_gram15_checked box12272_2_gram16_checked

def box12272_2_gram12 : Tree 12 := .split 0 0x0 1 9 (49202486147500) box12272_2_gram13 box12272_2_gram14
private theorem box12272_2_gram12_checked : box12272_2_gram12.checkToFrom row12272Orientation.signs (fun _ => false) box12272_2_gram11_left = true :=
  Tree.checkToFrom_split_eq box12272_2_gram12_run box12272_2_gram12_left_eq box12272_2_gram12_right_eq box12272_2_gram13_checked box12272_2_gram14_checked

private def box12272_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_2_gram11_right.bind (run row12272Orientation.signs 27 0x612061a9a697219772966084976497a1a79184907490a14074304310a094a04190417431403143104031749643917091927197319310))).map Grid.toRows)
private def box12272_2_gram17_run0 : Option (Grid 12) := box12272_2_gram17_run0Rows.map Grid.ofRows
private theorem box12272_2_gram17_run0_eq : (box12272_2_gram11_right.bind (run row12272Orientation.signs 27 0x612061a9a697219772966084976497a1a79184907490a14074304310a094a04190417431403143104031749643917091927197319310)) = box12272_2_gram17_run0 := by decide +kernel

private theorem box12272_2_gram17_run : box12272_2_gram11_right.bind (run row12272Orientation.signs 27 0x612061a9a697219772966084976497a1a79184907490a14074304310a094a04190417431403143104031749643917091927197319310) = box12272_2_gram17_run0 :=
  box12272_2_gram17_run0_eq

def box12272_2_gram17 : Tree 12 := .close 27 0x612061a9a697219772966084976497a1a79184907490a14074304310a094a04190417431403143104031749643917091927197319310
private theorem box12272_2_gram17_checked : box12272_2_gram17.checkToFrom row12272Orientation.signs (fun _ => false) box12272_2_gram11_right = true :=
  Tree.checkToFrom_close_eq box12272_2_gram17_run (by decide +kernel)

def box12272_2_gram11 : Tree 12 := .split 1 0x6120 0 9 (-73494611206604) box12272_2_gram12 box12272_2_gram17
private theorem box12272_2_gram11_checked : box12272_2_gram11.checkToFrom row12272Orientation.signs (fun _ => false) box12272_2_gram10_left = true :=
  Tree.checkToFrom_split_eq box12272_2_gram11_run box12272_2_gram11_left_eq box12272_2_gram11_right_eq box12272_2_gram12_checked box12272_2_gram17_checked

private def box12272_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_2_gram10_right.bind (run row12272Orientation.signs 23 0x93414321931042639162906260324291923163214321213061204310321060324291923140312130431042103210))).map Grid.toRows)
private def box12272_2_gram18_run0 : Option (Grid 12) := box12272_2_gram18_run0Rows.map Grid.ofRows
private theorem box12272_2_gram18_run0_eq : (box12272_2_gram10_right.bind (run row12272Orientation.signs 23 0x93414321931042639162906260324291923163214321213061204310321060324291923140312130431042103210)) = box12272_2_gram18_run0 := by decide +kernel

private theorem box12272_2_gram18_run : box12272_2_gram10_right.bind (run row12272Orientation.signs 23 0x93414321931042639162906260324291923163214321213061204310321060324291923140312130431042103210) = box12272_2_gram18_run0 :=
  box12272_2_gram18_run0_eq

def box12272_2_gram18 : Tree 12 := .close 23 0x93414321931042639162906260324291923163214321213061204310321060324291923140312130431042103210
private theorem box12272_2_gram18_checked : box12272_2_gram18.checkToFrom row12272Orientation.signs (fun _ => false) box12272_2_gram10_right = true :=
  Tree.checkToFrom_close_eq box12272_2_gram18_run (by decide +kernel)

def box12272_2_gram10 : Tree 12 := .split 11 0x4031431040314310403143104031a194619443919371 1 2 (82651442371114) box12272_2_gram11 box12272_2_gram18
private theorem box12272_2_gram10_checked : box12272_2_gram10.checkToFrom row12272Orientation.signs (fun _ => false) box12272_2_gram9_left = true :=
  Tree.checkToFrom_split_eq box12272_2_gram10_run box12272_2_gram10_left_eq box12272_2_gram10_right_eq box12272_2_gram11_checked box12272_2_gram18_checked

private def box12272_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_2_gram9_right.bind (run row12272Orientation.signs 12 0x91a4a194a2919371a34191a4a19461944391937191a4a194))).map Grid.toRows)
private def box12272_2_gram19_run0 : Option (Grid 12) := box12272_2_gram19_run0Rows.map Grid.ofRows
private theorem box12272_2_gram19_run0_eq : (box12272_2_gram9_right.bind (run row12272Orientation.signs 12 0x91a4a194a2919371a34191a4a19461944391937191a4a194)) = box12272_2_gram19_run0 := by decide +kernel

private theorem box12272_2_gram19_run : box12272_2_gram9_right.bind (run row12272Orientation.signs 12 0x91a4a194a2919371a34191a4a19461944391937191a4a194) = box12272_2_gram19_run0 :=
  box12272_2_gram19_run0_eq

private def box12272_2_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_2_gram19_run0 0 0 1 2 (82651442371114) false).map Grid.toRows)
private def box12272_2_gram19_left : Option (Grid 12) := box12272_2_gram19_leftRows.map Grid.ofRows
private theorem box12272_2_gram19_left_eq : splitChild? row12272Orientation.signs box12272_2_gram19_run0 0 0 1 2 (82651442371114) false = box12272_2_gram19_left := by decide +kernel

private def box12272_2_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_2_gram19_run0 0 0 1 2 (82651442371114) true).map Grid.toRows)
private def box12272_2_gram19_right : Option (Grid 12) := box12272_2_gram19_rightRows.map Grid.ofRows
private theorem box12272_2_gram19_right_eq : splitChild? row12272Orientation.signs box12272_2_gram19_run0 0 0 1 2 (82651442371114) true = box12272_2_gram19_right := by decide +kernel

private def box12272_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_2_gram19_left.bind (run row12272Orientation.signs 1 0x3210))).map Grid.toRows)
private def box12272_2_gram20_run0 : Option (Grid 12) := box12272_2_gram20_run0Rows.map Grid.ofRows
private theorem box12272_2_gram20_run0_eq : (box12272_2_gram19_left.bind (run row12272Orientation.signs 1 0x3210)) = box12272_2_gram20_run0 := by decide +kernel

private theorem box12272_2_gram20_run : box12272_2_gram19_left.bind (run row12272Orientation.signs 1 0x3210) = box12272_2_gram20_run0 :=
  box12272_2_gram20_run0_eq

private def box12272_2_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_2_gram20_run0 0 0 0 9 (-73494611206604) false).map Grid.toRows)
private def box12272_2_gram20_left : Option (Grid 12) := box12272_2_gram20_leftRows.map Grid.ofRows
private theorem box12272_2_gram20_left_eq : splitChild? row12272Orientation.signs box12272_2_gram20_run0 0 0 0 9 (-73494611206604) false = box12272_2_gram20_left := by decide +kernel

private def box12272_2_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_2_gram20_run0 0 0 0 9 (-73494611206604) true).map Grid.toRows)
private def box12272_2_gram20_right : Option (Grid 12) := box12272_2_gram20_rightRows.map Grid.ofRows
private theorem box12272_2_gram20_right_eq : splitChild? row12272Orientation.signs box12272_2_gram20_run0 0 0 0 9 (-73494611206604) true = box12272_2_gram20_right := by decide +kernel

private def box12272_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_2_gram20_left.bind (run row12272Orientation.signs 7 0x61a9a693a321a391a29192319310))).map Grid.toRows)
private def box12272_2_gram21_run0 : Option (Grid 12) := box12272_2_gram21_run0Rows.map Grid.ofRows
private theorem box12272_2_gram21_run0_eq : (box12272_2_gram20_left.bind (run row12272Orientation.signs 7 0x61a9a693a321a391a29192319310)) = box12272_2_gram21_run0 := by decide +kernel

private theorem box12272_2_gram21_run : box12272_2_gram20_left.bind (run row12272Orientation.signs 7 0x61a9a693a321a391a29192319310) = box12272_2_gram21_run0 :=
  box12272_2_gram21_run0_eq

private def box12272_2_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_2_gram21_run0 0 0 1 2 (49202486147500) false).map Grid.toRows)
private def box12272_2_gram21_left : Option (Grid 12) := box12272_2_gram21_leftRows.map Grid.ofRows
private theorem box12272_2_gram21_left_eq : splitChild? row12272Orientation.signs box12272_2_gram21_run0 0 0 1 2 (49202486147500) false = box12272_2_gram21_left := by decide +kernel

private def box12272_2_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_2_gram21_run0 0 0 1 2 (49202486147500) true).map Grid.toRows)
private def box12272_2_gram21_right : Option (Grid 12) := box12272_2_gram21_rightRows.map Grid.ofRows
private theorem box12272_2_gram21_right_eq : splitChild? row12272Orientation.signs box12272_2_gram21_run0 0 0 1 2 (49202486147500) true = box12272_2_gram21_right := by decide +kernel

private def box12272_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_2_gram21_left.bind (run row12272Orientation.signs 6 0x716272a1a291923161203210))).map Grid.toRows)
private def box12272_2_gram22_run0 : Option (Grid 12) := box12272_2_gram22_run0Rows.map Grid.ofRows
private theorem box12272_2_gram22_run0_eq : (box12272_2_gram21_left.bind (run row12272Orientation.signs 6 0x716272a1a291923161203210)) = box12272_2_gram22_run0 := by decide +kernel

private theorem box12272_2_gram22_run : box12272_2_gram21_left.bind (run row12272Orientation.signs 6 0x716272a1a291923161203210) = box12272_2_gram22_run0 :=
  box12272_2_gram22_run0_eq

def box12272_2_gram22 : Tree 12 := .close 6 0x716272a1a291923161203210
private theorem box12272_2_gram22_checked : box12272_2_gram22.checkToFrom row12272Orientation.signs (fun _ => false) box12272_2_gram21_left = true :=
  Tree.checkToFrom_close_eq box12272_2_gram22_run (by decide +kernel)

private def box12272_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_2_gram21_right.bind (run row12272Orientation.signs 5 0x716272a1a29192313210))).map Grid.toRows)
private def box12272_2_gram23_run0 : Option (Grid 12) := box12272_2_gram23_run0Rows.map Grid.ofRows
private theorem box12272_2_gram23_run0_eq : (box12272_2_gram21_right.bind (run row12272Orientation.signs 5 0x716272a1a29192313210)) = box12272_2_gram23_run0 := by decide +kernel

private theorem box12272_2_gram23_run : box12272_2_gram21_right.bind (run row12272Orientation.signs 5 0x716272a1a29192313210) = box12272_2_gram23_run0 :=
  box12272_2_gram23_run0_eq

def box12272_2_gram23 : Tree 12 := .close 5 0x716272a1a29192313210
private theorem box12272_2_gram23_checked : box12272_2_gram23.checkToFrom row12272Orientation.signs (fun _ => false) box12272_2_gram21_right = true :=
  Tree.checkToFrom_close_eq box12272_2_gram23_run (by decide +kernel)

def box12272_2_gram21 : Tree 12 := .split 7 0x61a9a693a321a391a29192319310 1 2 (49202486147500) box12272_2_gram22 box12272_2_gram23
private theorem box12272_2_gram21_checked : box12272_2_gram21.checkToFrom row12272Orientation.signs (fun _ => false) box12272_2_gram20_left = true :=
  Tree.checkToFrom_split_eq box12272_2_gram21_run box12272_2_gram21_left_eq box12272_2_gram21_right_eq box12272_2_gram22_checked box12272_2_gram23_checked

private def box12272_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_2_gram20_right.bind (run row12272Orientation.signs 6 0x947697a174a1a79197319310))).map Grid.toRows)
private def box12272_2_gram24_run0 : Option (Grid 12) := box12272_2_gram24_run0Rows.map Grid.ofRows
private theorem box12272_2_gram24_run0_eq : (box12272_2_gram20_right.bind (run row12272Orientation.signs 6 0x947697a174a1a79197319310)) = box12272_2_gram24_run0 := by decide +kernel

private theorem box12272_2_gram24_run : box12272_2_gram20_right.bind (run row12272Orientation.signs 6 0x947697a174a1a79197319310) = box12272_2_gram24_run0 :=
  box12272_2_gram24_run0_eq

def box12272_2_gram24 : Tree 12 := .close 6 0x947697a174a1a79197319310
private theorem box12272_2_gram24_checked : box12272_2_gram24.checkToFrom row12272Orientation.signs (fun _ => false) box12272_2_gram20_right = true :=
  Tree.checkToFrom_close_eq box12272_2_gram24_run (by decide +kernel)

def box12272_2_gram20 : Tree 12 := .split 1 0x3210 0 9 (-73494611206604) box12272_2_gram21 box12272_2_gram24
private theorem box12272_2_gram20_checked : box12272_2_gram20.checkToFrom row12272Orientation.signs (fun _ => false) box12272_2_gram19_left = true :=
  Tree.checkToFrom_split_eq box12272_2_gram20_run box12272_2_gram20_left_eq box12272_2_gram20_right_eq box12272_2_gram21_checked box12272_2_gram24_checked

private def box12272_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_2_gram19_right.bind (run row12272Orientation.signs 22 0xa762a73272a1a691a391a2717261a721a32121306120321061a9a296a6936032a29192317231a32121303210))).map Grid.toRows)
private def box12272_2_gram25_run0 : Option (Grid 12) := box12272_2_gram25_run0Rows.map Grid.ofRows
private theorem box12272_2_gram25_run0_eq : (box12272_2_gram19_right.bind (run row12272Orientation.signs 22 0xa762a73272a1a691a391a2717261a721a32121306120321061a9a296a6936032a29192317231a32121303210)) = box12272_2_gram25_run0 := by decide +kernel

private theorem box12272_2_gram25_run : box12272_2_gram19_right.bind (run row12272Orientation.signs 22 0xa762a73272a1a691a391a2717261a721a32121306120321061a9a296a6936032a29192317231a32121303210) = box12272_2_gram25_run0 :=
  box12272_2_gram25_run0_eq

def box12272_2_gram25 : Tree 12 := .close 22 0xa762a73272a1a691a391a2717261a721a32121306120321061a9a296a6936032a29192317231a32121303210
private theorem box12272_2_gram25_checked : box12272_2_gram25.checkToFrom row12272Orientation.signs (fun _ => false) box12272_2_gram19_right = true :=
  Tree.checkToFrom_close_eq box12272_2_gram25_run (by decide +kernel)

def box12272_2_gram19 : Tree 12 := .split 12 0x91a4a194a2919371a34191a4a19461944391937191a4a194 1 2 (82651442371114) box12272_2_gram20 box12272_2_gram25
private theorem box12272_2_gram19_checked : box12272_2_gram19.checkToFrom row12272Orientation.signs (fun _ => false) box12272_2_gram9_right = true :=
  Tree.checkToFrom_split_eq box12272_2_gram19_run box12272_2_gram19_left_eq box12272_2_gram19_right_eq box12272_2_gram20_checked box12272_2_gram25_checked

def box12272_2_gram9 : Tree 12 := .split 0 0x0 1 9 (82651442371114) box12272_2_gram10 box12272_2_gram19
private theorem box12272_2_gram9_checked : box12272_2_gram9.checkToFrom row12272Orientation.signs (fun _ => false) box12272_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box12272_2_gram9_run box12272_2_gram9_left_eq box12272_2_gram9_right_eq box12272_2_gram10_checked box12272_2_gram19_checked

def box12272_2_gram1 : Tree 12 := .split 0 0x0 0 9 (-117122592488720) box12272_2_gram2 box12272_2_gram9
private theorem box12272_2_gram1_checked : box12272_2_gram1.checkToFrom row12272Orientation.signs (fun _ => false) box12272_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box12272_2_gram1_run box12272_2_gram1_left_eq box12272_2_gram1_right_eq box12272_2_gram2_checked box12272_2_gram9_checked

private theorem box12272_2_gram26_run : box12272_2_gram0_right.bind (run row12272Orientation.signs 0 0x0) = box12272_2_gram0_right :=
  run_from_zero row12272Orientation.signs 0 box12272_2_gram0_right

private def box12272_2_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_2_gram0_right 0 0 0 9 (57389332639746) false).map Grid.toRows)
private def box12272_2_gram26_left : Option (Grid 12) := box12272_2_gram26_leftRows.map Grid.ofRows
private theorem box12272_2_gram26_left_eq : splitChild? row12272Orientation.signs box12272_2_gram0_right 0 0 0 9 (57389332639746) false = box12272_2_gram26_left := by decide +kernel

private def box12272_2_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_2_gram0_right 0 0 0 9 (57389332639746) true).map Grid.toRows)
private def box12272_2_gram26_right : Option (Grid 12) := box12272_2_gram26_rightRows.map Grid.ofRows
private theorem box12272_2_gram26_right_eq : splitChild? row12272Orientation.signs box12272_2_gram0_right 0 0 0 9 (57389332639746) true = box12272_2_gram26_right := by decide +kernel

private theorem box12272_2_gram27_run : box12272_2_gram26_left.bind (run row12272Orientation.signs 0 0x0) = box12272_2_gram26_left :=
  run_from_zero row12272Orientation.signs 0 box12272_2_gram26_left

private def box12272_2_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_2_gram26_left 0 0 1 9 (82651442371114) false).map Grid.toRows)
private def box12272_2_gram27_left : Option (Grid 12) := box12272_2_gram27_leftRows.map Grid.ofRows
private theorem box12272_2_gram27_left_eq : splitChild? row12272Orientation.signs box12272_2_gram26_left 0 0 1 9 (82651442371114) false = box12272_2_gram27_left := by decide +kernel

private def box12272_2_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12272Orientation.signs box12272_2_gram26_left 0 0 1 9 (82651442371114) true).map Grid.toRows)
private def box12272_2_gram27_right : Option (Grid 12) := box12272_2_gram27_rightRows.map Grid.ofRows
private theorem box12272_2_gram27_right_eq : splitChild? row12272Orientation.signs box12272_2_gram26_left 0 0 1 9 (82651442371114) true = box12272_2_gram27_right := by decide +kernel

private def box12272_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_2_gram27_left.bind (run row12272Orientation.signs 9 0x804180314031819091808193439193719310))).map Grid.toRows)
private def box12272_2_gram28_run0 : Option (Grid 12) := box12272_2_gram28_run0Rows.map Grid.ofRows
private theorem box12272_2_gram28_run0_eq : (box12272_2_gram27_left.bind (run row12272Orientation.signs 9 0x804180314031819091808193439193719310)) = box12272_2_gram28_run0 := by decide +kernel

private theorem box12272_2_gram28_run : box12272_2_gram27_left.bind (run row12272Orientation.signs 9 0x804180314031819091808193439193719310) = box12272_2_gram28_run0 :=
  box12272_2_gram28_run0_eq

def box12272_2_gram28 : Tree 12 := .close 9 0x804180314031819091808193439193719310
private theorem box12272_2_gram28_checked : box12272_2_gram28.checkToFrom row12272Orientation.signs (fun _ => false) box12272_2_gram27_left = true :=
  Tree.checkToFrom_close_eq box12272_2_gram28_run (by decide +kernel)

private def box12272_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_2_gram27_right.bind (run row12272Orientation.signs 9 0x4197749697a174a1a7919731931091a4a194))).map Grid.toRows)
private def box12272_2_gram29_run0 : Option (Grid 12) := box12272_2_gram29_run0Rows.map Grid.ofRows
private theorem box12272_2_gram29_run0_eq : (box12272_2_gram27_right.bind (run row12272Orientation.signs 9 0x4197749697a174a1a7919731931091a4a194)) = box12272_2_gram29_run0 := by decide +kernel

private theorem box12272_2_gram29_run : box12272_2_gram27_right.bind (run row12272Orientation.signs 9 0x4197749697a174a1a7919731931091a4a194) = box12272_2_gram29_run0 :=
  box12272_2_gram29_run0_eq

def box12272_2_gram29 : Tree 12 := .close 9 0x4197749697a174a1a7919731931091a4a194
private theorem box12272_2_gram29_checked : box12272_2_gram29.checkToFrom row12272Orientation.signs (fun _ => false) box12272_2_gram27_right = true :=
  Tree.checkToFrom_close_eq box12272_2_gram29_run (by decide +kernel)

def box12272_2_gram27 : Tree 12 := .split 0 0x0 1 9 (82651442371114) box12272_2_gram28 box12272_2_gram29
private theorem box12272_2_gram27_checked : box12272_2_gram27.checkToFrom row12272Orientation.signs (fun _ => false) box12272_2_gram26_left = true :=
  Tree.checkToFrom_split_eq box12272_2_gram27_run box12272_2_gram27_left_eq box12272_2_gram27_right_eq box12272_2_gram28_checked box12272_2_gram29_checked

private def box12272_2_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12272_2_gram26_right.bind (run row12272Orientation.signs 9 0x309193719031913091a4a194917393109380))).map Grid.toRows)
private def box12272_2_gram30_run0 : Option (Grid 12) := box12272_2_gram30_run0Rows.map Grid.ofRows
private theorem box12272_2_gram30_run0_eq : (box12272_2_gram26_right.bind (run row12272Orientation.signs 9 0x309193719031913091a4a194917393109380)) = box12272_2_gram30_run0 := by decide +kernel

private theorem box12272_2_gram30_run : box12272_2_gram26_right.bind (run row12272Orientation.signs 9 0x309193719031913091a4a194917393109380) = box12272_2_gram30_run0 :=
  box12272_2_gram30_run0_eq

def box12272_2_gram30 : Tree 12 := .close 9 0x309193719031913091a4a194917393109380
private theorem box12272_2_gram30_checked : box12272_2_gram30.checkToFrom row12272Orientation.signs (fun _ => false) box12272_2_gram26_right = true :=
  Tree.checkToFrom_close_eq box12272_2_gram30_run (by decide +kernel)

def box12272_2_gram26 : Tree 12 := .split 0 0x0 0 9 (57389332639746) box12272_2_gram27 box12272_2_gram30
private theorem box12272_2_gram26_checked : box12272_2_gram26.checkToFrom row12272Orientation.signs (fun _ => false) box12272_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box12272_2_gram26_run box12272_2_gram26_left_eq box12272_2_gram26_right_eq box12272_2_gram27_checked box12272_2_gram30_checked

def box12272_2_gram0 : Tree 12 := .split 11 0x9041213091a4a1943210a2b591a4a194a04140312130 0 9 (-29866629924487) box12272_2_gram1 box12272_2_gram26
private theorem box12272_2_gram0_checked : box12272_2_gram0.checkToFrom row12272Orientation.signs (fun _ => false) box12272_2_start = true :=
  Tree.checkToFrom_split_eq box12272_2_gram0_run box12272_2_gram0_left_eq box12272_2_gram0_right_eq box12272_2_gram1_checked box12272_2_gram26_checked

def box12272_2 : CoherenceTree 12 := .box box12272_2_gram0

theorem box12272_2_checked : box12272_2.withAngles row12272Pattern row12272Orientation.signs row12272Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12272Pattern) (s := row12272Orientation.signs) (cuts := row12272Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box12272_2_gram0)
    box12272_2_start_eq box12272_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
