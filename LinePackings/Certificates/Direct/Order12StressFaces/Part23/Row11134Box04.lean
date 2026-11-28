module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11134Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11134Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11134 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11134_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11134Pattern row11134Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box11134_4_start : Option (Grid 12) := box11134_4_startRows.map Grid.ofRows
private theorem box11134_4_start_eq : (some (angleStart row11134Pattern row11134Cuts (205265626766245, 205635062673177))) = box11134_4_start := by decide +kernel

private def box11134_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_4_start.bind (run row11134Orientation.signs 7 0xb39893b8b398321093b8b3982140))).map Grid.toRows)
private def box11134_4_gram0_run0 : Option (Grid 12) := box11134_4_gram0_run0Rows.map Grid.ofRows
private theorem box11134_4_gram0_run0_eq : (box11134_4_start.bind (run row11134Orientation.signs 7 0xb39893b8b398321093b8b3982140)) = box11134_4_gram0_run0 := by decide +kernel

private theorem box11134_4_gram0_run : box11134_4_start.bind (run row11134Orientation.signs 7 0xb39893b8b398321093b8b3982140) = box11134_4_gram0_run0 :=
  box11134_4_gram0_run0_eq

private def box11134_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_4_gram0_run0 0 0 3 6 (111770001300543) false).map Grid.toRows)
private def box11134_4_gram0_left : Option (Grid 12) := box11134_4_gram0_leftRows.map Grid.ofRows
private theorem box11134_4_gram0_left_eq : splitChild? row11134Orientation.signs box11134_4_gram0_run0 0 0 3 6 (111770001300543) false = box11134_4_gram0_left := by decide +kernel

private def box11134_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_4_gram0_run0 0 0 3 6 (111770001300543) true).map Grid.toRows)
private def box11134_4_gram0_right : Option (Grid 12) := box11134_4_gram0_rightRows.map Grid.ofRows
private theorem box11134_4_gram0_right_eq : splitChild? row11134Orientation.signs box11134_4_gram0_run0 0 0 3 6 (111770001300543) true = box11134_4_gram0_right := by decide +kernel

private theorem box11134_4_gram1_run : box11134_4_gram0_left.bind (run row11134Orientation.signs 0 0x0) = box11134_4_gram0_left :=
  run_from_zero row11134Orientation.signs 0 box11134_4_gram0_left

private def box11134_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_4_gram0_left 0 0 3 4 (100681131799397) false).map Grid.toRows)
private def box11134_4_gram1_left : Option (Grid 12) := box11134_4_gram1_leftRows.map Grid.ofRows
private theorem box11134_4_gram1_left_eq : splitChild? row11134Orientation.signs box11134_4_gram0_left 0 0 3 4 (100681131799397) false = box11134_4_gram1_left := by decide +kernel

private def box11134_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_4_gram0_left 0 0 3 4 (100681131799397) true).map Grid.toRows)
private def box11134_4_gram1_right : Option (Grid 12) := box11134_4_gram1_rightRows.map Grid.ofRows
private theorem box11134_4_gram1_right_eq : splitChild? row11134Orientation.signs box11134_4_gram0_left 0 0 3 4 (100681131799397) true = box11134_4_gram1_right := by decide +kernel

private theorem box11134_4_gram2_run : box11134_4_gram1_left.bind (run row11134Orientation.signs 0 0x0) = box11134_4_gram1_left :=
  run_from_zero row11134Orientation.signs 0 box11134_4_gram1_left

private def box11134_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_4_gram1_left 0 0 3 6 (64837470614226) false).map Grid.toRows)
private def box11134_4_gram2_left : Option (Grid 12) := box11134_4_gram2_leftRows.map Grid.ofRows
private theorem box11134_4_gram2_left_eq : splitChild? row11134Orientation.signs box11134_4_gram1_left 0 0 3 6 (64837470614226) false = box11134_4_gram2_left := by decide +kernel

private def box11134_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_4_gram1_left 0 0 3 6 (64837470614226) true).map Grid.toRows)
private def box11134_4_gram2_right : Option (Grid 12) := box11134_4_gram2_rightRows.map Grid.ofRows
private theorem box11134_4_gram2_right_eq : splitChild? row11134Orientation.signs box11134_4_gram1_left 0 0 3 6 (64837470614226) true = box11134_4_gram2_right := by decide +kernel

private def box11134_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_4_gram2_left.bind (run row11134Orientation.signs 5 0x632032b4b39893646031))).map Grid.toRows)
private def box11134_4_gram3_run0 : Option (Grid 12) := box11134_4_gram3_run0Rows.map Grid.ofRows
private theorem box11134_4_gram3_run0_eq : (box11134_4_gram2_left.bind (run row11134Orientation.signs 5 0x632032b4b39893646031)) = box11134_4_gram3_run0 := by decide +kernel

private theorem box11134_4_gram3_run : box11134_4_gram2_left.bind (run row11134Orientation.signs 5 0x632032b4b39893646031) = box11134_4_gram3_run0 :=
  box11134_4_gram3_run0_eq

def box11134_4_gram3 : Tree 12 := .close 5 0x632032b4b39893646031
private theorem box11134_4_gram3_checked : box11134_4_gram3.checkToFrom row11134Orientation.signs (fun _ => false) box11134_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box11134_4_gram3_run (by decide +kernel)

private def box11134_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_4_gram2_right.bind (run row11134Orientation.signs 2 0x87618163))).map Grid.toRows)
private def box11134_4_gram4_run0 : Option (Grid 12) := box11134_4_gram4_run0Rows.map Grid.ofRows
private theorem box11134_4_gram4_run0_eq : (box11134_4_gram2_right.bind (run row11134Orientation.signs 2 0x87618163)) = box11134_4_gram4_run0 := by decide +kernel

private theorem box11134_4_gram4_run : box11134_4_gram2_right.bind (run row11134Orientation.signs 2 0x87618163) = box11134_4_gram4_run0 :=
  box11134_4_gram4_run0_eq

private def box11134_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_4_gram4_run0 0 0 3 4 (59293035863653) false).map Grid.toRows)
private def box11134_4_gram4_left : Option (Grid 12) := box11134_4_gram4_leftRows.map Grid.ofRows
private theorem box11134_4_gram4_left_eq : splitChild? row11134Orientation.signs box11134_4_gram4_run0 0 0 3 4 (59293035863653) false = box11134_4_gram4_left := by decide +kernel

private def box11134_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_4_gram4_run0 0 0 3 4 (59293035863653) true).map Grid.toRows)
private def box11134_4_gram4_right : Option (Grid 12) := box11134_4_gram4_rightRows.map Grid.ofRows
private theorem box11134_4_gram4_right_eq : splitChild? row11134Orientation.signs box11134_4_gram4_run0 0 0 3 4 (59293035863653) true = box11134_4_gram4_right := by decide +kernel

private def box11134_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_4_gram4_left.bind (run row11134Orientation.signs 9 0xb43232613241213032b43240b39893644031))).map Grid.toRows)
private def box11134_4_gram5_run0 : Option (Grid 12) := box11134_4_gram5_run0Rows.map Grid.ofRows
private theorem box11134_4_gram5_run0_eq : (box11134_4_gram4_left.bind (run row11134Orientation.signs 9 0xb43232613241213032b43240b39893644031)) = box11134_4_gram5_run0 := by decide +kernel

private theorem box11134_4_gram5_run : box11134_4_gram4_left.bind (run row11134Orientation.signs 9 0xb43232613241213032b43240b39893644031) = box11134_4_gram5_run0 :=
  box11134_4_gram5_run0_eq

def box11134_4_gram5 : Tree 12 := .close 9 0xb43232613241213032b43240b39893644031
private theorem box11134_4_gram5_checked : box11134_4_gram5.checkToFrom row11134Orientation.signs (fun _ => false) box11134_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box11134_4_gram5_run (by decide +kernel)

private def box11134_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_4_gram4_right.bind (run row11134Orientation.signs 15 0x8642843242808240842082b99264827372634263b2439243b34232404031))).map Grid.toRows)
private def box11134_4_gram6_run0 : Option (Grid 12) := box11134_4_gram6_run0Rows.map Grid.ofRows
private theorem box11134_4_gram6_run0_eq : (box11134_4_gram4_right.bind (run row11134Orientation.signs 15 0x8642843242808240842082b99264827372634263b2439243b34232404031)) = box11134_4_gram6_run0 := by decide +kernel

private theorem box11134_4_gram6_run : box11134_4_gram4_right.bind (run row11134Orientation.signs 15 0x8642843242808240842082b99264827372634263b2439243b34232404031) = box11134_4_gram6_run0 :=
  box11134_4_gram6_run0_eq

def box11134_4_gram6 : Tree 12 := .close 15 0x8642843242808240842082b99264827372634263b2439243b34232404031
private theorem box11134_4_gram6_checked : box11134_4_gram6.checkToFrom row11134Orientation.signs (fun _ => false) box11134_4_gram4_right = true :=
  Tree.checkToFrom_close_eq box11134_4_gram6_run (by decide +kernel)

def box11134_4_gram4 : Tree 12 := .split 2 0x87618163 3 4 (59293035863653) box11134_4_gram5 box11134_4_gram6
private theorem box11134_4_gram4_checked : box11134_4_gram4.checkToFrom row11134Orientation.signs (fun _ => false) box11134_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box11134_4_gram4_run box11134_4_gram4_left_eq box11134_4_gram4_right_eq box11134_4_gram5_checked box11134_4_gram6_checked

def box11134_4_gram2 : Tree 12 := .split 0 0x0 3 6 (64837470614226) box11134_4_gram3 box11134_4_gram4
private theorem box11134_4_gram2_checked : box11134_4_gram2.checkToFrom row11134Orientation.signs (fun _ => false) box11134_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box11134_4_gram2_run box11134_4_gram2_left_eq box11134_4_gram2_right_eq box11134_4_gram3_checked box11134_4_gram4_checked

private def box11134_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_4_gram1_right.bind (run row11134Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11134_4_gram7_run0 : Option (Grid 12) := box11134_4_gram7_run0Rows.map Grid.ofRows
private theorem box11134_4_gram7_run0_eq : (box11134_4_gram1_right.bind (run row11134Orientation.signs 1 0x3041)) = box11134_4_gram7_run0 := by decide +kernel

private theorem box11134_4_gram7_run : box11134_4_gram1_right.bind (run row11134Orientation.signs 1 0x3041) = box11134_4_gram7_run0 :=
  box11134_4_gram7_run0_eq

def box11134_4_gram7 : Tree 12 := .close 1 0x3041
private theorem box11134_4_gram7_checked : box11134_4_gram7.checkToFrom row11134Orientation.signs (fun _ => false) box11134_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box11134_4_gram7_run (by decide +kernel)

def box11134_4_gram1 : Tree 12 := .split 0 0x0 3 4 (100681131799397) box11134_4_gram2 box11134_4_gram7
private theorem box11134_4_gram1_checked : box11134_4_gram1.checkToFrom row11134Orientation.signs (fun _ => false) box11134_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box11134_4_gram1_run box11134_4_gram1_left_eq box11134_4_gram1_right_eq box11134_4_gram2_checked box11134_4_gram7_checked

private def box11134_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_4_gram0_right.bind (run row11134Orientation.signs 3 0xb39893764362))).map Grid.toRows)
private def box11134_4_gram8_run0 : Option (Grid 12) := box11134_4_gram8_run0Rows.map Grid.ofRows
private theorem box11134_4_gram8_run0_eq : (box11134_4_gram0_right.bind (run row11134Orientation.signs 3 0xb39893764362)) = box11134_4_gram8_run0 := by decide +kernel

private theorem box11134_4_gram8_run : box11134_4_gram0_right.bind (run row11134Orientation.signs 3 0xb39893764362) = box11134_4_gram8_run0 :=
  box11134_4_gram8_run0_eq

private def box11134_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_4_gram8_run0 0 0 3 4 (73597145592400) false).map Grid.toRows)
private def box11134_4_gram8_left : Option (Grid 12) := box11134_4_gram8_leftRows.map Grid.ofRows
private theorem box11134_4_gram8_left_eq : splitChild? row11134Orientation.signs box11134_4_gram8_run0 0 0 3 4 (73597145592400) false = box11134_4_gram8_left := by decide +kernel

private def box11134_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_4_gram8_run0 0 0 3 4 (73597145592400) true).map Grid.toRows)
private def box11134_4_gram8_right : Option (Grid 12) := box11134_4_gram8_rightRows.map Grid.ofRows
private theorem box11134_4_gram8_right_eq : splitChild? row11134Orientation.signs box11134_4_gram8_run0 0 0 3 4 (73597145592400) true = box11134_4_gram8_right := by decide +kernel

private def box11134_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_4_gram8_left.bind (run row11134Orientation.signs 32 0x93b8b398a397429632b492a3b3422130321093b8b398a397a2b532b4ba93b243b3422130321093b8b398a39732b4b243b3422130321093b8b39832b4b243b3422130321093b8b39832b4b243b3422130321093b8b39832b4b243b342a3422130321093b8b39832b4b243b3422130321093b8b39832b4b243b342213093b8b39832b4b24393b8b398b34293b8b243b3423240b3989364b2434031))).map Grid.toRows)
private def box11134_4_gram9_run0 : Option (Grid 12) := box11134_4_gram9_run0Rows.map Grid.ofRows
private theorem box11134_4_gram9_run0_eq : (box11134_4_gram8_left.bind (run row11134Orientation.signs 32 0x93b8b398a397429632b492a3b3422130321093b8b398a397a2b532b4ba93b243b3422130321093b8b398a39732b4b243b3422130321093b8b39832b4b243b3422130321093b8b39832b4b243b3422130321093b8b39832b4b243b342a3422130321093b8b39832b4b243b3422130321093b8b39832b4b243b342213093b8b39832b4b24393b8b398b34293b8b243b3423240b3989364b2434031)) = box11134_4_gram9_run0 := by decide +kernel

private def box11134_4_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_4_gram9_run0.bind (run row11134Orientation.signs 32 0x93b8b398a397429632b492a3b3422130321093b8b398a397a2b532b4ba93b243b3422130321093b8b398a39732b4b243b3422130321093b8b39832b4b243b3422130321093b8b39832b4b243b3422130321093b8b39832b4b243))).map Grid.toRows)
private def box11134_4_gram9_run32 : Option (Grid 12) := box11134_4_gram9_run32Rows.map Grid.ofRows
private theorem box11134_4_gram9_run32_eq : (box11134_4_gram9_run0.bind (run row11134Orientation.signs 32 0x93b8b398a397429632b492a3b3422130321093b8b398a397a2b532b4ba93b243b3422130321093b8b398a39732b4b243b3422130321093b8b39832b4b243b3422130321093b8b39832b4b243b3422130321093b8b39832b4b243)) = box11134_4_gram9_run32 := by decide +kernel

private def box11134_4_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_4_gram9_run32.bind (run row11134Orientation.signs 13 0x93b8b398a397429632b492a3b3422130321093b8b398a397a2b5))).map Grid.toRows)
private def box11134_4_gram9_run64 : Option (Grid 12) := box11134_4_gram9_run64Rows.map Grid.ofRows
private theorem box11134_4_gram9_run64_eq : (box11134_4_gram9_run32.bind (run row11134Orientation.signs 13 0x93b8b398a397429632b492a3b3422130321093b8b398a397a2b5)) = box11134_4_gram9_run64 := by decide +kernel

private theorem box11134_4_gram9_run : box11134_4_gram8_left.bind (run row11134Orientation.signs 77 0x93b8b398a397429632b492a3b3422130321093b8b398a397a2b532b4ba93b243b3422130321093b8b398a39732b4b243b3422130321093b8b39832b4b243b3422130321093b8b39832b4b243b3422130321093b8b39832b4b243b342a3422130321093b8b39832b4b243b3422130321093b8b39832b4b243b342213093b8b39832b4b24393b8b398b34293b8b243b3423240b3989364b2434031) = box11134_4_gram9_run64 :=
  run_from_eq row11134Orientation.signs 32 45 0x93b8b398a397429632b492a3b3422130321093b8b398a397a2b532b4ba93b243b3422130321093b8b398a39732b4b243b3422130321093b8b39832b4b243b3422130321093b8b39832b4b243b3422130321093b8b39832b4b243b342a3422130321093b8b39832b4b243b3422130321093b8b39832b4b243b342213093b8b39832b4b24393b8b398b34293b8b243b3423240b3989364b2434031 box11134_4_gram9_run0_eq (run_from_eq row11134Orientation.signs 32 13 0x93b8b398a397429632b492a3b3422130321093b8b398a397a2b532b4ba93b243b3422130321093b8b398a39732b4b243b3422130321093b8b39832b4b243b3422130321093b8b39832b4b243b3422130321093b8b39832b4b243 box11134_4_gram9_run32_eq (box11134_4_gram9_run64_eq))

private def box11134_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_4_gram9_run64 0 0 3 6 (144680911785258) false).map Grid.toRows)
private def box11134_4_gram9_left : Option (Grid 12) := box11134_4_gram9_leftRows.map Grid.ofRows
private theorem box11134_4_gram9_left_eq : splitChild? row11134Orientation.signs box11134_4_gram9_run64 0 0 3 6 (144680911785258) false = box11134_4_gram9_left := by decide +kernel

private def box11134_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11134Orientation.signs box11134_4_gram9_run64 0 0 3 6 (144680911785258) true).map Grid.toRows)
private def box11134_4_gram9_right : Option (Grid 12) := box11134_4_gram9_rightRows.map Grid.ofRows
private theorem box11134_4_gram9_right_eq : splitChild? row11134Orientation.signs box11134_4_gram9_run64 0 0 3 6 (144680911785258) true = box11134_4_gram9_right := by decide +kernel

private def box11134_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_4_gram9_left.bind (run row11134Orientation.signs 26 0x321032a993b8a2b5b2a521b4ba93b183a2438162b342b14243212130321082b993b8b398a397429632b492a3b193916243212130))).map Grid.toRows)
private def box11134_4_gram10_run0 : Option (Grid 12) := box11134_4_gram10_run0Rows.map Grid.ofRows
private theorem box11134_4_gram10_run0_eq : (box11134_4_gram9_left.bind (run row11134Orientation.signs 26 0x321032a993b8a2b5b2a521b4ba93b183a2438162b342b14243212130321082b993b8b398a397429632b492a3b193916243212130)) = box11134_4_gram10_run0 := by decide +kernel

private theorem box11134_4_gram10_run : box11134_4_gram9_left.bind (run row11134Orientation.signs 26 0x321032a993b8a2b5b2a521b4ba93b183a2438162b342b14243212130321082b993b8b398a397429632b492a3b193916243212130) = box11134_4_gram10_run0 :=
  box11134_4_gram10_run0_eq

def box11134_4_gram10 : Tree 12 := .close 26 0x321032a993b8a2b5b2a521b4ba93b183a2438162b342b14243212130321082b993b8b398a397429632b492a3b193916243212130
private theorem box11134_4_gram10_checked : box11134_4_gram10.checkToFrom row11134Orientation.signs (fun _ => false) box11134_4_gram9_left = true :=
  Tree.checkToFrom_close_eq box11134_4_gram10_run (by decide +kernel)

private def box11134_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_4_gram9_right.bind (run row11134Orientation.signs 11 0xb2a5ba93a943b243a2434362b3423261432121303210))).map Grid.toRows)
private def box11134_4_gram11_run0 : Option (Grid 12) := box11134_4_gram11_run0Rows.map Grid.ofRows
private theorem box11134_4_gram11_run0_eq : (box11134_4_gram9_right.bind (run row11134Orientation.signs 11 0xb2a5ba93a943b243a2434362b3423261432121303210)) = box11134_4_gram11_run0 := by decide +kernel

private theorem box11134_4_gram11_run : box11134_4_gram9_right.bind (run row11134Orientation.signs 11 0xb2a5ba93a943b243a2434362b3423261432121303210) = box11134_4_gram11_run0 :=
  box11134_4_gram11_run0_eq

def box11134_4_gram11 : Tree 12 := .close 11 0xb2a5ba93a943b243a2434362b3423261432121303210
private theorem box11134_4_gram11_checked : box11134_4_gram11.checkToFrom row11134Orientation.signs (fun _ => false) box11134_4_gram9_right = true :=
  Tree.checkToFrom_close_eq box11134_4_gram11_run (by decide +kernel)

def box11134_4_gram9 : Tree 12 := .split 77 0x93b8b398a397429632b492a3b3422130321093b8b398a397a2b532b4ba93b243b3422130321093b8b398a39732b4b243b3422130321093b8b39832b4b243b3422130321093b8b39832b4b243b3422130321093b8b39832b4b243b342a3422130321093b8b39832b4b243b3422130321093b8b39832b4b243b342213093b8b39832b4b24393b8b398b34293b8b243b3423240b3989364b2434031 3 6 (144680911785258) box11134_4_gram10 box11134_4_gram11
private theorem box11134_4_gram9_checked : box11134_4_gram9.checkToFrom row11134Orientation.signs (fun _ => false) box11134_4_gram8_left = true :=
  Tree.checkToFrom_split_eq box11134_4_gram9_run box11134_4_gram9_left_eq box11134_4_gram9_right_eq box11134_4_gram10_checked box11134_4_gram11_checked

private def box11134_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11134_4_gram8_right.bind (run row11134Orientation.signs 2 0x31203264))).map Grid.toRows)
private def box11134_4_gram12_run0 : Option (Grid 12) := box11134_4_gram12_run0Rows.map Grid.ofRows
private theorem box11134_4_gram12_run0_eq : (box11134_4_gram8_right.bind (run row11134Orientation.signs 2 0x31203264)) = box11134_4_gram12_run0 := by decide +kernel

private theorem box11134_4_gram12_run : box11134_4_gram8_right.bind (run row11134Orientation.signs 2 0x31203264) = box11134_4_gram12_run0 :=
  box11134_4_gram12_run0_eq

def box11134_4_gram12 : Tree 12 := .close 2 0x31203264
private theorem box11134_4_gram12_checked : box11134_4_gram12.checkToFrom row11134Orientation.signs (fun _ => false) box11134_4_gram8_right = true :=
  Tree.checkToFrom_close_eq box11134_4_gram12_run (by decide +kernel)

def box11134_4_gram8 : Tree 12 := .split 3 0xb39893764362 3 4 (73597145592400) box11134_4_gram9 box11134_4_gram12
private theorem box11134_4_gram8_checked : box11134_4_gram8.checkToFrom row11134Orientation.signs (fun _ => false) box11134_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box11134_4_gram8_run box11134_4_gram8_left_eq box11134_4_gram8_right_eq box11134_4_gram9_checked box11134_4_gram12_checked

def box11134_4_gram0 : Tree 12 := .split 7 0xb39893b8b398321093b8b3982140 3 6 (111770001300543) box11134_4_gram1 box11134_4_gram8
private theorem box11134_4_gram0_checked : box11134_4_gram0.checkToFrom row11134Orientation.signs (fun _ => false) box11134_4_start = true :=
  Tree.checkToFrom_split_eq box11134_4_gram0_run box11134_4_gram0_left_eq box11134_4_gram0_right_eq box11134_4_gram1_checked box11134_4_gram8_checked

def box11134_4 : CoherenceTree 12 := .box box11134_4_gram0

theorem box11134_4_checked : box11134_4.withAngles row11134Pattern row11134Orientation.signs row11134Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11134Pattern) (s := row11134Orientation.signs) (cuts := row11134Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box11134_4_gram0)
    box11134_4_start_eq box11134_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
