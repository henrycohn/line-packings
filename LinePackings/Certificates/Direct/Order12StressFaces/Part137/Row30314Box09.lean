module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30314Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30314Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30314 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30314_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30314Pattern row30314Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box30314_9_start : Option (Grid 12) := box30314_9_startRows.map Grid.ofRows
private theorem box30314_9_start_eq : (some (angleStart row30314Pattern row30314Cuts (207112806300908, 207482242207841))) = box30314_9_start := by decide +kernel

private theorem box30314_9_gram0_run : box30314_9_start.bind (run row30314Orientation.signs 0 0x0) = box30314_9_start :=
  run_from_zero row30314Orientation.signs 0 box30314_9_start

private def box30314_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_9_start 0 0 8 9 (113417175218204) false).map Grid.toRows)
private def box30314_9_gram0_left : Option (Grid 12) := box30314_9_gram0_leftRows.map Grid.ofRows
private theorem box30314_9_gram0_left_eq : splitChild? row30314Orientation.signs box30314_9_start 0 0 8 9 (113417175218204) false = box30314_9_gram0_left := by decide +kernel

private def box30314_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_9_start 0 0 8 9 (113417175218204) true).map Grid.toRows)
private def box30314_9_gram0_right : Option (Grid 12) := box30314_9_gram0_rightRows.map Grid.ofRows
private theorem box30314_9_gram0_right_eq : splitChild? row30314Orientation.signs box30314_9_start 0 0 8 9 (113417175218204) true = box30314_9_gram0_right := by decide +kernel

private def box30314_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_9_gram0_left.bind (run row30314Orientation.signs 1 0xb498))).map Grid.toRows)
private def box30314_9_gram1_run0 : Option (Grid 12) := box30314_9_gram1_run0Rows.map Grid.ofRows
private theorem box30314_9_gram1_run0_eq : (box30314_9_gram0_left.bind (run row30314Orientation.signs 1 0xb498)) = box30314_9_gram1_run0 := by decide +kernel

private theorem box30314_9_gram1_run : box30314_9_gram0_left.bind (run row30314Orientation.signs 1 0xb498) = box30314_9_gram1_run0 :=
  box30314_9_gram1_run0_eq

private def box30314_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_9_gram1_run0 0 0 9 10 (115545919763295) false).map Grid.toRows)
private def box30314_9_gram1_left : Option (Grid 12) := box30314_9_gram1_leftRows.map Grid.ofRows
private theorem box30314_9_gram1_left_eq : splitChild? row30314Orientation.signs box30314_9_gram1_run0 0 0 9 10 (115545919763295) false = box30314_9_gram1_left := by decide +kernel

private def box30314_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_9_gram1_run0 0 0 9 10 (115545919763295) true).map Grid.toRows)
private def box30314_9_gram1_right : Option (Grid 12) := box30314_9_gram1_rightRows.map Grid.ofRows
private theorem box30314_9_gram1_right_eq : splitChild? row30314Orientation.signs box30314_9_gram1_run0 0 0 9 10 (115545919763295) true = box30314_9_gram1_right := by decide +kernel

private def box30314_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_9_gram1_left.bind (run row30314Orientation.signs 3 0x75a991a5a295))).map Grid.toRows)
private def box30314_9_gram2_run0 : Option (Grid 12) := box30314_9_gram2_run0Rows.map Grid.ofRows
private theorem box30314_9_gram2_run0_eq : (box30314_9_gram1_left.bind (run row30314Orientation.signs 3 0x75a991a5a295)) = box30314_9_gram2_run0 := by decide +kernel

private theorem box30314_9_gram2_run : box30314_9_gram1_left.bind (run row30314Orientation.signs 3 0x75a991a5a295) = box30314_9_gram2_run0 :=
  box30314_9_gram2_run0_eq

private def box30314_9_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_9_gram2_run0 0 0 8 9 (68367291040059) false).map Grid.toRows)
private def box30314_9_gram2_left : Option (Grid 12) := box30314_9_gram2_leftRows.map Grid.ofRows
private theorem box30314_9_gram2_left_eq : splitChild? row30314Orientation.signs box30314_9_gram2_run0 0 0 8 9 (68367291040059) false = box30314_9_gram2_left := by decide +kernel

private def box30314_9_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_9_gram2_run0 0 0 8 9 (68367291040059) true).map Grid.toRows)
private def box30314_9_gram2_right : Option (Grid 12) := box30314_9_gram2_rightRows.map Grid.ofRows
private theorem box30314_9_gram2_right_eq : splitChild? row30314Orientation.signs box30314_9_gram2_run0 0 0 8 9 (68367291040059) true = box30314_9_gram2_right := by decide +kernel

private def box30314_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_9_gram2_left.bind (run row30314Orientation.signs 5 0xb49898b4b49898b4b498))).map Grid.toRows)
private def box30314_9_gram3_run0 : Option (Grid 12) := box30314_9_gram3_run0Rows.map Grid.ofRows
private theorem box30314_9_gram3_run0_eq : (box30314_9_gram2_left.bind (run row30314Orientation.signs 5 0xb49898b4b49898b4b498)) = box30314_9_gram3_run0 := by decide +kernel

private theorem box30314_9_gram3_run : box30314_9_gram2_left.bind (run row30314Orientation.signs 5 0xb49898b4b49898b4b498) = box30314_9_gram3_run0 :=
  box30314_9_gram3_run0_eq

def box30314_9_gram3 : Tree 12 := .close 5 0xb49898b4b49898b4b498
private theorem box30314_9_gram3_checked : box30314_9_gram3.checkToFrom row30314Orientation.signs (fun _ => false) box30314_9_gram2_left = true :=
  Tree.checkToFrom_close_eq box30314_9_gram3_run (by decide +kernel)

private def box30314_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_9_gram2_right.bind (run row30314Orientation.signs 4 0x64b886a9b4988194))).map Grid.toRows)
private def box30314_9_gram4_run0 : Option (Grid 12) := box30314_9_gram4_run0Rows.map Grid.ofRows
private theorem box30314_9_gram4_run0_eq : (box30314_9_gram2_right.bind (run row30314Orientation.signs 4 0x64b886a9b4988194)) = box30314_9_gram4_run0 := by decide +kernel

private theorem box30314_9_gram4_run : box30314_9_gram2_right.bind (run row30314Orientation.signs 4 0x64b886a9b4988194) = box30314_9_gram4_run0 :=
  box30314_9_gram4_run0_eq

private def box30314_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_9_gram4_run0 0 0 9 10 (71560407857695) false).map Grid.toRows)
private def box30314_9_gram4_left : Option (Grid 12) := box30314_9_gram4_leftRows.map Grid.ofRows
private theorem box30314_9_gram4_left_eq : splitChild? row30314Orientation.signs box30314_9_gram4_run0 0 0 9 10 (71560407857695) false = box30314_9_gram4_left := by decide +kernel

private def box30314_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_9_gram4_run0 0 0 9 10 (71560407857695) true).map Grid.toRows)
private def box30314_9_gram4_right : Option (Grid 12) := box30314_9_gram4_rightRows.map Grid.ofRows
private theorem box30314_9_gram4_right_eq : splitChild? row30314Orientation.signs box30314_9_gram4_run0 0 0 9 10 (71560407857695) true = box30314_9_gram4_right := by decide +kernel

private def box30314_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_9_gram4_left.bind (run row30314Orientation.signs 25 0x81b6b1a681a461a4ba94b19481946174647261726152a49172914271425164a972a971a921a972a591a5a295a195719591a4))).map Grid.toRows)
private def box30314_9_gram5_run0 : Option (Grid 12) := box30314_9_gram5_run0Rows.map Grid.ofRows
private theorem box30314_9_gram5_run0_eq : (box30314_9_gram4_left.bind (run row30314Orientation.signs 25 0x81b6b1a681a461a4ba94b19481946174647261726152a49172914271425164a972a971a921a972a591a5a295a195719591a4)) = box30314_9_gram5_run0 := by decide +kernel

private theorem box30314_9_gram5_run : box30314_9_gram4_left.bind (run row30314Orientation.signs 25 0x81b6b1a681a461a4ba94b19481946174647261726152a49172914271425164a972a971a921a972a591a5a295a195719591a4) = box30314_9_gram5_run0 :=
  box30314_9_gram5_run0_eq

def box30314_9_gram5 : Tree 12 := .close 25 0x81b6b1a681a461a4ba94b19481946174647261726152a49172914271425164a972a971a921a972a591a5a295a195719591a4
private theorem box30314_9_gram5_checked : box30314_9_gram5.checkToFrom row30314Orientation.signs (fun _ => false) box30314_9_gram4_left = true :=
  Tree.checkToFrom_close_eq box30314_9_gram5_run (by decide +kernel)

private def box30314_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_9_gram4_right.bind (run row30314Orientation.signs 5 0x42b9b29664b886a964a9))).map Grid.toRows)
private def box30314_9_gram6_run0 : Option (Grid 12) := box30314_9_gram6_run0Rows.map Grid.ofRows
private theorem box30314_9_gram6_run0_eq : (box30314_9_gram4_right.bind (run row30314Orientation.signs 5 0x42b9b29664b886a964a9)) = box30314_9_gram6_run0 := by decide +kernel

private theorem box30314_9_gram6_run : box30314_9_gram4_right.bind (run row30314Orientation.signs 5 0x42b9b29664b886a964a9) = box30314_9_gram6_run0 :=
  box30314_9_gram6_run0_eq

private def box30314_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_9_gram6_run0 0 0 8 9 (90892233129131) false).map Grid.toRows)
private def box30314_9_gram6_left : Option (Grid 12) := box30314_9_gram6_leftRows.map Grid.ofRows
private theorem box30314_9_gram6_left_eq : splitChild? row30314Orientation.signs box30314_9_gram6_run0 0 0 8 9 (90892233129131) false = box30314_9_gram6_left := by decide +kernel

private def box30314_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_9_gram6_run0 0 0 8 9 (90892233129131) true).map Grid.toRows)
private def box30314_9_gram6_right : Option (Grid 12) := box30314_9_gram6_rightRows.map Grid.ofRows
private theorem box30314_9_gram6_right_eq : splitChild? row30314Orientation.signs box30314_9_gram6_run0 0 0 8 9 (90892233129131) true = box30314_9_gram6_right := by decide +kernel

private def box30314_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_9_gram6_left.bind (run row30314Orientation.signs 2 0x54b8b498))).map Grid.toRows)
private def box30314_9_gram7_run0 : Option (Grid 12) := box30314_9_gram7_run0Rows.map Grid.ofRows
private theorem box30314_9_gram7_run0_eq : (box30314_9_gram6_left.bind (run row30314Orientation.signs 2 0x54b8b498)) = box30314_9_gram7_run0 := by decide +kernel

private theorem box30314_9_gram7_run : box30314_9_gram6_left.bind (run row30314Orientation.signs 2 0x54b8b498) = box30314_9_gram7_run0 :=
  box30314_9_gram7_run0_eq

private def box30314_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_9_gram7_run0 0 0 9 10 (93553163810495) false).map Grid.toRows)
private def box30314_9_gram7_left : Option (Grid 12) := box30314_9_gram7_leftRows.map Grid.ofRows
private theorem box30314_9_gram7_left_eq : splitChild? row30314Orientation.signs box30314_9_gram7_run0 0 0 9 10 (93553163810495) false = box30314_9_gram7_left := by decide +kernel

private def box30314_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_9_gram7_run0 0 0 9 10 (93553163810495) true).map Grid.toRows)
private def box30314_9_gram7_right : Option (Grid 12) := box30314_9_gram7_rightRows.map Grid.ofRows
private theorem box30314_9_gram7_right_eq : splitChild? row30314Orientation.signs box30314_9_gram7_run0 0 0 9 10 (93553163810495) true = box30314_9_gram7_right := by decide +kernel

private def box30314_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_9_gram7_left.bind (run row30314Orientation.signs 17 0x982181a9219882b6b29482948194425154a921a9a49882a642a691a5a295a19591a4))).map Grid.toRows)
private def box30314_9_gram8_run0 : Option (Grid 12) := box30314_9_gram8_run0Rows.map Grid.ofRows
private theorem box30314_9_gram8_run0_eq : (box30314_9_gram7_left.bind (run row30314Orientation.signs 17 0x982181a9219882b6b29482948194425154a921a9a49882a642a691a5a295a19591a4)) = box30314_9_gram8_run0 := by decide +kernel

private theorem box30314_9_gram8_run : box30314_9_gram7_left.bind (run row30314Orientation.signs 17 0x982181a9219882b6b29482948194425154a921a9a49882a642a691a5a295a19591a4) = box30314_9_gram8_run0 :=
  box30314_9_gram8_run0_eq

def box30314_9_gram8 : Tree 12 := .close 17 0x982181a9219882b6b29482948194425154a921a9a49882a642a691a5a295a19591a4
private theorem box30314_9_gram8_checked : box30314_9_gram8.checkToFrom row30314Orientation.signs (fun _ => false) box30314_9_gram7_left = true :=
  Tree.checkToFrom_close_eq box30314_9_gram8_run (by decide +kernel)

private def box30314_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_9_gram7_right.bind (run row30314Orientation.signs 21 0x918491828152984282b6b2948294425142a62194425164b85498219882a642a686a964a954a9b29696a4))).map Grid.toRows)
private def box30314_9_gram9_run0 : Option (Grid 12) := box30314_9_gram9_run0Rows.map Grid.ofRows
private theorem box30314_9_gram9_run0_eq : (box30314_9_gram7_right.bind (run row30314Orientation.signs 21 0x918491828152984282b6b2948294425142a62194425164b85498219882a642a686a964a954a9b29696a4)) = box30314_9_gram9_run0 := by decide +kernel

private theorem box30314_9_gram9_run : box30314_9_gram7_right.bind (run row30314Orientation.signs 21 0x918491828152984282b6b2948294425142a62194425164b85498219882a642a686a964a954a9b29696a4) = box30314_9_gram9_run0 :=
  box30314_9_gram9_run0_eq

def box30314_9_gram9 : Tree 12 := .close 21 0x918491828152984282b6b2948294425142a62194425164b85498219882a642a686a964a954a9b29696a4
private theorem box30314_9_gram9_checked : box30314_9_gram9.checkToFrom row30314Orientation.signs (fun _ => false) box30314_9_gram7_right = true :=
  Tree.checkToFrom_close_eq box30314_9_gram9_run (by decide +kernel)

def box30314_9_gram7 : Tree 12 := .split 2 0x54b8b498 9 10 (93553163810495) box30314_9_gram8 box30314_9_gram9
private theorem box30314_9_gram7_checked : box30314_9_gram7.checkToFrom row30314Orientation.signs (fun _ => false) box30314_9_gram6_left = true :=
  Tree.checkToFrom_split_eq box30314_9_gram7_run box30314_9_gram7_left_eq box30314_9_gram7_right_eq box30314_9_gram8_checked box30314_9_gram9_checked

private def box30314_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_9_gram6_right.bind (run row30314Orientation.signs 23 0x928182b6b2949184815282514251b296218582942194425196b8219882a642a642b986a964b854b8b49882958194))).map Grid.toRows)
private def box30314_9_gram10_run0 : Option (Grid 12) := box30314_9_gram10_run0Rows.map Grid.ofRows
private theorem box30314_9_gram10_run0_eq : (box30314_9_gram6_right.bind (run row30314Orientation.signs 23 0x928182b6b2949184815282514251b296218582942194425196b8219882a642a642b986a964b854b8b49882958194)) = box30314_9_gram10_run0 := by decide +kernel

private theorem box30314_9_gram10_run : box30314_9_gram6_right.bind (run row30314Orientation.signs 23 0x928182b6b2949184815282514251b296218582942194425196b8219882a642a642b986a964b854b8b49882958194) = box30314_9_gram10_run0 :=
  box30314_9_gram10_run0_eq

def box30314_9_gram10 : Tree 12 := .close 23 0x928182b6b2949184815282514251b296218582942194425196b8219882a642a642b986a964b854b8b49882958194
private theorem box30314_9_gram10_checked : box30314_9_gram10.checkToFrom row30314Orientation.signs (fun _ => false) box30314_9_gram6_right = true :=
  Tree.checkToFrom_close_eq box30314_9_gram10_run (by decide +kernel)

def box30314_9_gram6 : Tree 12 := .split 5 0x42b9b29664b886a964a9 8 9 (90892233129131) box30314_9_gram7 box30314_9_gram10
private theorem box30314_9_gram6_checked : box30314_9_gram6.checkToFrom row30314Orientation.signs (fun _ => false) box30314_9_gram4_right = true :=
  Tree.checkToFrom_split_eq box30314_9_gram6_run box30314_9_gram6_left_eq box30314_9_gram6_right_eq box30314_9_gram7_checked box30314_9_gram10_checked

def box30314_9_gram4 : Tree 12 := .split 4 0x64b886a9b4988194 9 10 (71560407857695) box30314_9_gram5 box30314_9_gram6
private theorem box30314_9_gram4_checked : box30314_9_gram4.checkToFrom row30314Orientation.signs (fun _ => false) box30314_9_gram2_right = true :=
  Tree.checkToFrom_split_eq box30314_9_gram4_run box30314_9_gram4_left_eq box30314_9_gram4_right_eq box30314_9_gram5_checked box30314_9_gram6_checked

def box30314_9_gram2 : Tree 12 := .split 3 0x75a991a5a295 8 9 (68367291040059) box30314_9_gram3 box30314_9_gram4
private theorem box30314_9_gram2_checked : box30314_9_gram2.checkToFrom row30314Orientation.signs (fun _ => false) box30314_9_gram1_left = true :=
  Tree.checkToFrom_split_eq box30314_9_gram2_run box30314_9_gram2_left_eq box30314_9_gram2_right_eq box30314_9_gram3_checked box30314_9_gram4_checked

private def box30314_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_9_gram1_right.bind (run row30314Orientation.signs 11 0x82a642a6a29696a442b964b8b19486a964a9a39791a4))).map Grid.toRows)
private def box30314_9_gram11_run0 : Option (Grid 12) := box30314_9_gram11_run0Rows.map Grid.ofRows
private theorem box30314_9_gram11_run0_eq : (box30314_9_gram1_right.bind (run row30314Orientation.signs 11 0x82a642a6a29696a442b964b8b19486a964a9a39791a4)) = box30314_9_gram11_run0 := by decide +kernel

private theorem box30314_9_gram11_run : box30314_9_gram1_right.bind (run row30314Orientation.signs 11 0x82a642a6a29696a442b964b8b19486a964a9a39791a4) = box30314_9_gram11_run0 :=
  box30314_9_gram11_run0_eq

private def box30314_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_9_gram11_run0 0 0 8 9 (68367291040059) false).map Grid.toRows)
private def box30314_9_gram11_left : Option (Grid 12) := box30314_9_gram11_leftRows.map Grid.ofRows
private theorem box30314_9_gram11_left_eq : splitChild? row30314Orientation.signs box30314_9_gram11_run0 0 0 8 9 (68367291040059) false = box30314_9_gram11_left := by decide +kernel

private def box30314_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_9_gram11_run0 0 0 8 9 (68367291040059) true).map Grid.toRows)
private def box30314_9_gram11_right : Option (Grid 12) := box30314_9_gram11_rightRows.map Grid.ofRows
private theorem box30314_9_gram11_right_eq : splitChild? row30314Orientation.signs box30314_9_gram11_run0 0 0 8 9 (68367291040059) true = box30314_9_gram11_right := by decide +kernel

private def box30314_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_9_gram11_left.bind (run row30314Orientation.signs 5 0xb49898b4b49898b4b498))).map Grid.toRows)
private def box30314_9_gram12_run0 : Option (Grid 12) := box30314_9_gram12_run0Rows.map Grid.ofRows
private theorem box30314_9_gram12_run0_eq : (box30314_9_gram11_left.bind (run row30314Orientation.signs 5 0xb49898b4b49898b4b498)) = box30314_9_gram12_run0 := by decide +kernel

private theorem box30314_9_gram12_run : box30314_9_gram11_left.bind (run row30314Orientation.signs 5 0xb49898b4b49898b4b498) = box30314_9_gram12_run0 :=
  box30314_9_gram12_run0_eq

def box30314_9_gram12 : Tree 12 := .close 5 0xb49898b4b49898b4b498
private theorem box30314_9_gram12_checked : box30314_9_gram12.checkToFrom row30314Orientation.signs (fun _ => false) box30314_9_gram11_left = true :=
  Tree.checkToFrom_close_eq box30314_9_gram12_run (by decide +kernel)

private def box30314_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_9_gram11_right.bind (run row30314Orientation.signs 32 0x432121303120321042a621a64396a2963296619496b363926152321031ba65b864b863a893a7b1a42194a964425186a954b8ba98b498a3982198829682958194))).map Grid.toRows)
private def box30314_9_gram13_run0 : Option (Grid 12) := box30314_9_gram13_run0Rows.map Grid.ofRows
private theorem box30314_9_gram13_run0_eq : (box30314_9_gram11_right.bind (run row30314Orientation.signs 32 0x432121303120321042a621a64396a2963296619496b363926152321031ba65b864b863a893a7b1a42194a964425186a954b8ba98b498a3982198829682958194)) = box30314_9_gram13_run0 := by decide +kernel

private theorem box30314_9_gram13_run : box30314_9_gram11_right.bind (run row30314Orientation.signs 32 0x432121303120321042a621a64396a2963296619496b363926152321031ba65b864b863a893a7b1a42194a964425186a954b8ba98b498a3982198829682958194) = box30314_9_gram13_run0 :=
  box30314_9_gram13_run0_eq

def box30314_9_gram13 : Tree 12 := .close 32 0x432121303120321042a621a64396a2963296619496b363926152321031ba65b864b863a893a7b1a42194a964425186a954b8ba98b498a3982198829682958194
private theorem box30314_9_gram13_checked : box30314_9_gram13.checkToFrom row30314Orientation.signs (fun _ => false) box30314_9_gram11_right = true :=
  Tree.checkToFrom_close_eq box30314_9_gram13_run (by decide +kernel)

def box30314_9_gram11 : Tree 12 := .split 11 0x82a642a6a29696a442b964b8b19486a964a9a39791a4 8 9 (68367291040059) box30314_9_gram12 box30314_9_gram13
private theorem box30314_9_gram11_checked : box30314_9_gram11.checkToFrom row30314Orientation.signs (fun _ => false) box30314_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box30314_9_gram11_run box30314_9_gram11_left_eq box30314_9_gram11_right_eq box30314_9_gram12_checked box30314_9_gram13_checked

def box30314_9_gram1 : Tree 12 := .split 1 0xb498 9 10 (115545919763295) box30314_9_gram2 box30314_9_gram11
private theorem box30314_9_gram1_checked : box30314_9_gram1.checkToFrom row30314Orientation.signs (fun _ => false) box30314_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box30314_9_gram1_run box30314_9_gram1_left_eq box30314_9_gram1_right_eq box30314_9_gram2_checked box30314_9_gram11_checked

private def box30314_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_9_gram0_right.bind (run row30314Orientation.signs 17 0xb185b18431a8b498a39893858194985353a7719586a97598a39853988295a9859185))).map Grid.toRows)
private def box30314_9_gram14_run0 : Option (Grid 12) := box30314_9_gram14_run0Rows.map Grid.ofRows
private theorem box30314_9_gram14_run0_eq : (box30314_9_gram0_right.bind (run row30314Orientation.signs 17 0xb185b18431a8b498a39893858194985353a7719586a97598a39853988295a9859185)) = box30314_9_gram14_run0 := by decide +kernel

private theorem box30314_9_gram14_run : box30314_9_gram0_right.bind (run row30314Orientation.signs 17 0xb185b18431a8b498a39893858194985353a7719586a97598a39853988295a9859185) = box30314_9_gram14_run0 :=
  box30314_9_gram14_run0_eq

private def box30314_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_9_gram14_run0 0 0 9 10 (81152842550363) false).map Grid.toRows)
private def box30314_9_gram14_left : Option (Grid 12) := box30314_9_gram14_leftRows.map Grid.ofRows
private theorem box30314_9_gram14_left_eq : splitChild? row30314Orientation.signs box30314_9_gram14_run0 0 0 9 10 (81152842550363) false = box30314_9_gram14_left := by decide +kernel

private def box30314_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30314Orientation.signs box30314_9_gram14_run0 0 0 9 10 (81152842550363) true).map Grid.toRows)
private def box30314_9_gram14_right : Option (Grid 12) := box30314_9_gram14_rightRows.map Grid.ofRows
private theorem box30314_9_gram14_right_eq : splitChild? row30314Orientation.signs box30314_9_gram14_run0 0 0 9 10 (81152842550363) true = box30314_9_gram14_right := by decide +kernel

private def box30314_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_9_gram14_left.bind (run row30314Orientation.signs 32 0x21b8b298b19882b6b2a6b285b18581949184ba938293938286728152983287a1a291a381ba5182513120321071a921a9b19882a672a591a5a295a195719591a4))).map Grid.toRows)
private def box30314_9_gram15_run0 : Option (Grid 12) := box30314_9_gram15_run0Rows.map Grid.ofRows
private theorem box30314_9_gram15_run0_eq : (box30314_9_gram14_left.bind (run row30314Orientation.signs 32 0x21b8b298b19882b6b2a6b285b18581949184ba938293938286728152983287a1a291a381ba5182513120321071a921a9b19882a672a591a5a295a195719591a4)) = box30314_9_gram15_run0 := by decide +kernel

private theorem box30314_9_gram15_run : box30314_9_gram14_left.bind (run row30314Orientation.signs 32 0x21b8b298b19882b6b2a6b285b18581949184ba938293938286728152983287a1a291a381ba5182513120321071a921a9b19882a672a591a5a295a195719591a4) = box30314_9_gram15_run0 :=
  box30314_9_gram15_run0_eq

def box30314_9_gram15 : Tree 12 := .close 32 0x21b8b298b19882b6b2a6b285b18581949184ba938293938286728152983287a1a291a381ba5182513120321071a921a9b19882a672a591a5a295a195719591a4
private theorem box30314_9_gram15_checked : box30314_9_gram15.checkToFrom row30314Orientation.signs (fun _ => false) box30314_9_gram14_left = true :=
  Tree.checkToFrom_close_eq box30314_9_gram15_run (by decide +kernel)

private def box30314_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30314_9_gram14_right.bind (run row30314Orientation.signs 25 0x82518231213031203210218782a6a2963296a2957285718596b3a983726363a8759893a787a38293a98386a9a39893a7a395))).map Grid.toRows)
private def box30314_9_gram16_run0 : Option (Grid 12) := box30314_9_gram16_run0Rows.map Grid.ofRows
private theorem box30314_9_gram16_run0_eq : (box30314_9_gram14_right.bind (run row30314Orientation.signs 25 0x82518231213031203210218782a6a2963296a2957285718596b3a983726363a8759893a787a38293a98386a9a39893a7a395)) = box30314_9_gram16_run0 := by decide +kernel

private theorem box30314_9_gram16_run : box30314_9_gram14_right.bind (run row30314Orientation.signs 25 0x82518231213031203210218782a6a2963296a2957285718596b3a983726363a8759893a787a38293a98386a9a39893a7a395) = box30314_9_gram16_run0 :=
  box30314_9_gram16_run0_eq

def box30314_9_gram16 : Tree 12 := .close 25 0x82518231213031203210218782a6a2963296a2957285718596b3a983726363a8759893a787a38293a98386a9a39893a7a395
private theorem box30314_9_gram16_checked : box30314_9_gram16.checkToFrom row30314Orientation.signs (fun _ => false) box30314_9_gram14_right = true :=
  Tree.checkToFrom_close_eq box30314_9_gram16_run (by decide +kernel)

def box30314_9_gram14 : Tree 12 := .split 17 0xb185b18431a8b498a39893858194985353a7719586a97598a39853988295a9859185 9 10 (81152842550363) box30314_9_gram15 box30314_9_gram16
private theorem box30314_9_gram14_checked : box30314_9_gram14.checkToFrom row30314Orientation.signs (fun _ => false) box30314_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box30314_9_gram14_run box30314_9_gram14_left_eq box30314_9_gram14_right_eq box30314_9_gram15_checked box30314_9_gram16_checked

def box30314_9_gram0 : Tree 12 := .split 0 0x0 8 9 (113417175218204) box30314_9_gram1 box30314_9_gram14
private theorem box30314_9_gram0_checked : box30314_9_gram0.checkToFrom row30314Orientation.signs (fun _ => false) box30314_9_start = true :=
  Tree.checkToFrom_split_eq box30314_9_gram0_run box30314_9_gram0_left_eq box30314_9_gram0_right_eq box30314_9_gram1_checked box30314_9_gram14_checked

def box30314_9 : CoherenceTree 12 := .box box30314_9_gram0

theorem box30314_9_checked : box30314_9.withAngles row30314Pattern row30314Orientation.signs row30314Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30314Pattern) (s := row30314Orientation.signs) (cuts := row30314Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box30314_9_gram0)
    box30314_9_start_eq box30314_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
