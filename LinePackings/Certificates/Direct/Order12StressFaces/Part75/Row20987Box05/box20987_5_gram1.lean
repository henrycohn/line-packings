module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box05.Bounds

/-! # Gram checks for row 20987 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box20987_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_5_gram0_left.bind (run row20987Orientation.signs 16 0x54107032502121303210215321303210215321303210215321303210b0732153))).map Grid.toRows)
private def box20987_5_gram1_run0 : Option (Grid 12) := box20987_5_gram1_run0Rows.map Grid.ofRows
private theorem box20987_5_gram1_run0_eq : (box20987_5_gram0_left.bind (run row20987Orientation.signs 16 0x54107032502121303210215321303210215321303210215321303210b0732153)) = box20987_5_gram1_run0 := by decide +kernel

private theorem box20987_5_gram1_run : box20987_5_gram0_left.bind (run row20987Orientation.signs 16 0x54107032502121303210215321303210215321303210215321303210b0732153) = box20987_5_gram1_run0 :=
  box20987_5_gram1_run0_eq

private def box20987_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_5_gram1_run0 0 0 0 11 (-11656455697668) false).map Grid.toRows)
private def box20987_5_gram1_left : Option (Grid 12) := box20987_5_gram1_leftRows.map Grid.ofRows
private theorem box20987_5_gram1_left_eq : splitChild? row20987Orientation.signs box20987_5_gram1_run0 0 0 0 11 (-11656455697668) false = box20987_5_gram1_left := by decide +kernel

private def box20987_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_5_gram1_run0 0 0 0 11 (-11656455697668) true).map Grid.toRows)
private def box20987_5_gram1_right : Option (Grid 12) := box20987_5_gram1_rightRows.map Grid.ofRows
private theorem box20987_5_gram1_right_eq : splitChild? row20987Orientation.signs box20987_5_gram1_run0 0 0 0 11 (-11656455697668) true = box20987_5_gram1_right := by decide +kernel

private def box20987_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_5_gram1_left.bind (run row20987Orientation.signs 3 0x75b9b540b430))).map Grid.toRows)
private def box20987_5_gram2_run0 : Option (Grid 12) := box20987_5_gram2_run0Rows.map Grid.ofRows
private theorem box20987_5_gram2_run0_eq : (box20987_5_gram1_left.bind (run row20987Orientation.signs 3 0x75b9b540b430)) = box20987_5_gram2_run0 := by decide +kernel

private theorem box20987_5_gram2_run : box20987_5_gram1_left.bind (run row20987Orientation.signs 3 0x75b9b540b430) = box20987_5_gram2_run0 :=
  box20987_5_gram2_run0_eq

def box20987_5_gram2 : Tree 12 := .close 3 0x75b9b540b430
private theorem box20987_5_gram2_checked : box20987_5_gram2.checkToFrom row20987Orientation.signs (fun _ => false) box20987_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box20987_5_gram2_run (by decide +kernel)

private theorem box20987_5_gram3_run : box20987_5_gram1_right.bind (run row20987Orientation.signs 0 0x0) = box20987_5_gram1_right :=
  run_from_zero row20987Orientation.signs 0 box20987_5_gram1_right

private def box20987_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_5_gram1_right 0 0 0 7 (81113173487890) false).map Grid.toRows)
private def box20987_5_gram3_left : Option (Grid 12) := box20987_5_gram3_leftRows.map Grid.ofRows
private theorem box20987_5_gram3_left_eq : splitChild? row20987Orientation.signs box20987_5_gram1_right 0 0 0 7 (81113173487890) false = box20987_5_gram3_left := by decide +kernel

private def box20987_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_5_gram1_right 0 0 0 7 (81113173487890) true).map Grid.toRows)
private def box20987_5_gram3_right : Option (Grid 12) := box20987_5_gram3_rightRows.map Grid.ofRows
private theorem box20987_5_gram3_right_eq : splitChild? row20987Orientation.signs box20987_5_gram1_right 0 0 0 7 (81113173487890) true = box20987_5_gram3_right := by decide +kernel

private def box20987_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_5_gram3_left.bind (run row20987Orientation.signs 3 0x754154707130))).map Grid.toRows)
private def box20987_5_gram4_run0 : Option (Grid 12) := box20987_5_gram4_run0Rows.map Grid.ofRows
private theorem box20987_5_gram4_run0_eq : (box20987_5_gram3_left.bind (run row20987Orientation.signs 3 0x754154707130)) = box20987_5_gram4_run0 := by decide +kernel

private theorem box20987_5_gram4_run : box20987_5_gram3_left.bind (run row20987Orientation.signs 3 0x754154707130) = box20987_5_gram4_run0 :=
  box20987_5_gram4_run0_eq

def box20987_5_gram4 : Tree 12 := .close 3 0x754154707130
private theorem box20987_5_gram4_checked : box20987_5_gram4.checkToFrom row20987Orientation.signs (fun _ => false) box20987_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box20987_5_gram4_run (by decide +kernel)

private theorem box20987_5_gram5_run : box20987_5_gram3_right.bind (run row20987Orientation.signs 0 0x0) = box20987_5_gram3_right :=
  run_from_zero row20987Orientation.signs 0 box20987_5_gram3_right

private def box20987_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_5_gram3_right 0 0 0 11 (24619764926291) false).map Grid.toRows)
private def box20987_5_gram5_left : Option (Grid 12) := box20987_5_gram5_leftRows.map Grid.ofRows
private theorem box20987_5_gram5_left_eq : splitChild? row20987Orientation.signs box20987_5_gram3_right 0 0 0 11 (24619764926291) false = box20987_5_gram5_left := by decide +kernel

private def box20987_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_5_gram3_right 0 0 0 11 (24619764926291) true).map Grid.toRows)
private def box20987_5_gram5_right : Option (Grid 12) := box20987_5_gram5_rightRows.map Grid.ofRows
private theorem box20987_5_gram5_right_eq : splitChild? row20987Orientation.signs box20987_5_gram3_right 0 0 0 11 (24619764926291) true = box20987_5_gram5_right := by decide +kernel

private def box20987_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_5_gram5_left.bind (run row20987Orientation.signs 5 0xb13075b9b540b340b430))).map Grid.toRows)
private def box20987_5_gram6_run0 : Option (Grid 12) := box20987_5_gram6_run0Rows.map Grid.ofRows
private theorem box20987_5_gram6_run0_eq : (box20987_5_gram5_left.bind (run row20987Orientation.signs 5 0xb13075b9b540b340b430)) = box20987_5_gram6_run0 := by decide +kernel

private theorem box20987_5_gram6_run : box20987_5_gram5_left.bind (run row20987Orientation.signs 5 0xb13075b9b540b340b430) = box20987_5_gram6_run0 :=
  box20987_5_gram6_run0_eq

private def box20987_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_5_gram6_run0 0 0 0 7 (106823034835555) false).map Grid.toRows)
private def box20987_5_gram6_left : Option (Grid 12) := box20987_5_gram6_leftRows.map Grid.ofRows
private theorem box20987_5_gram6_left_eq : splitChild? row20987Orientation.signs box20987_5_gram6_run0 0 0 0 7 (106823034835555) false = box20987_5_gram6_left := by decide +kernel

private def box20987_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_5_gram6_run0 0 0 0 7 (106823034835555) true).map Grid.toRows)
private def box20987_5_gram6_right : Option (Grid 12) := box20987_5_gram6_rightRows.map Grid.ofRows
private theorem box20987_5_gram6_right_eq : splitChild? row20987Orientation.signs box20987_5_gram6_run0 0 0 0 7 (106823034835555) true = box20987_5_gram6_right := by decide +kernel

private def box20987_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_5_gram6_left.bind (run row20987Orientation.signs 18 0x75b99753934153415470b5407540541093b891b591755074b5735471b370734071407130))).map Grid.toRows)
private def box20987_5_gram7_run0 : Option (Grid 12) := box20987_5_gram7_run0Rows.map Grid.ofRows
private theorem box20987_5_gram7_run0_eq : (box20987_5_gram6_left.bind (run row20987Orientation.signs 18 0x75b99753934153415470b5407540541093b891b591755074b5735471b370734071407130)) = box20987_5_gram7_run0 := by decide +kernel

private theorem box20987_5_gram7_run : box20987_5_gram6_left.bind (run row20987Orientation.signs 18 0x75b99753934153415470b5407540541093b891b591755074b5735471b370734071407130) = box20987_5_gram7_run0 :=
  box20987_5_gram7_run0_eq

def box20987_5_gram7 : Tree 12 := .close 18 0x75b99753934153415470b5407540541093b891b591755074b5735471b370734071407130
private theorem box20987_5_gram7_checked : box20987_5_gram7.checkToFrom row20987Orientation.signs (fun _ => false) box20987_5_gram6_left = true :=
  Tree.checkToFrom_close_eq box20987_5_gram7_run (by decide +kernel)

private def box20987_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_5_gram6_right.bind (run row20987Orientation.signs 23 0x51b991b797b591b5b5739753b53275325371935132b0b370b2707140b130713093b891b570b3b573b07373b0b370))).map Grid.toRows)
private def box20987_5_gram8_run0 : Option (Grid 12) := box20987_5_gram8_run0Rows.map Grid.ofRows
private theorem box20987_5_gram8_run0_eq : (box20987_5_gram6_right.bind (run row20987Orientation.signs 23 0x51b991b797b591b5b5739753b53275325371935132b0b370b2707140b130713093b891b570b3b573b07373b0b370)) = box20987_5_gram8_run0 := by decide +kernel

private theorem box20987_5_gram8_run : box20987_5_gram6_right.bind (run row20987Orientation.signs 23 0x51b991b797b591b5b5739753b53275325371935132b0b370b2707140b130713093b891b570b3b573b07373b0b370) = box20987_5_gram8_run0 :=
  box20987_5_gram8_run0_eq

def box20987_5_gram8 : Tree 12 := .close 23 0x51b991b797b591b5b5739753b53275325371935132b0b370b2707140b130713093b891b570b3b573b07373b0b370
private theorem box20987_5_gram8_checked : box20987_5_gram8.checkToFrom row20987Orientation.signs (fun _ => false) box20987_5_gram6_right = true :=
  Tree.checkToFrom_close_eq box20987_5_gram8_run (by decide +kernel)

def box20987_5_gram6 : Tree 12 := .split 5 0xb13075b9b540b340b430 0 7 (106823034835555) box20987_5_gram7 box20987_5_gram8
private theorem box20987_5_gram6_checked : box20987_5_gram6.checkToFrom row20987Orientation.signs (fun _ => false) box20987_5_gram5_left = true :=
  Tree.checkToFrom_split_eq box20987_5_gram6_run box20987_5_gram6_left_eq box20987_5_gram6_right_eq box20987_5_gram7_checked box20987_5_gram8_checked

private theorem box20987_5_gram9_run : box20987_5_gram5_right.bind (run row20987Orientation.signs 0 0x0) = box20987_5_gram5_right :=
  run_from_zero row20987Orientation.signs 0 box20987_5_gram5_right

private def box20987_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_5_gram5_right 0 0 0 7 (106823034835555) false).map Grid.toRows)
private def box20987_5_gram9_left : Option (Grid 12) := box20987_5_gram9_leftRows.map Grid.ofRows
private theorem box20987_5_gram9_left_eq : splitChild? row20987Orientation.signs box20987_5_gram5_right 0 0 0 7 (106823034835555) false = box20987_5_gram9_left := by decide +kernel

private def box20987_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_5_gram5_right 0 0 0 7 (106823034835555) true).map Grid.toRows)
private def box20987_5_gram9_right : Option (Grid 12) := box20987_5_gram9_rightRows.map Grid.ofRows
private theorem box20987_5_gram9_right_eq : splitChild? row20987Orientation.signs box20987_5_gram5_right 0 0 0 7 (106823034835555) true = box20987_5_gram9_right := by decide +kernel

private def box20987_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_5_gram9_left.bind (run row20987Orientation.signs 30 0x53b993b8937598715371b340714093b797b591b5b4759175b57473547154705487b35470b5407540b340b130541050747541b470b370734071407130))).map Grid.toRows)
private def box20987_5_gram10_run0 : Option (Grid 12) := box20987_5_gram10_run0Rows.map Grid.ofRows
private theorem box20987_5_gram10_run0_eq : (box20987_5_gram9_left.bind (run row20987Orientation.signs 30 0x53b993b8937598715371b340714093b797b591b5b4759175b57473547154705487b35470b5407540b340b130541050747541b470b370734071407130)) = box20987_5_gram10_run0 := by decide +kernel

private theorem box20987_5_gram10_run : box20987_5_gram9_left.bind (run row20987Orientation.signs 30 0x53b993b8937598715371b340714093b797b591b5b4759175b57473547154705487b35470b5407540b340b130541050747541b470b370734071407130) = box20987_5_gram10_run0 :=
  box20987_5_gram10_run0_eq

def box20987_5_gram10 : Tree 12 := .close 30 0x53b993b8937598715371b340714093b797b591b5b4759175b57473547154705487b35470b5407540b340b130541050747541b470b370734071407130
private theorem box20987_5_gram10_checked : box20987_5_gram10.checkToFrom row20987Orientation.signs (fun _ => false) box20987_5_gram9_left = true :=
  Tree.checkToFrom_close_eq box20987_5_gram10_run (by decide +kernel)

private def box20987_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_5_gram9_right.bind (run row20987Orientation.signs 14 0x7364764063402130607232b0b37076406072703232b0b370b2707640))).map Grid.toRows)
private def box20987_5_gram11_run0 : Option (Grid 12) := box20987_5_gram11_run0Rows.map Grid.ofRows
private theorem box20987_5_gram11_run0_eq : (box20987_5_gram9_right.bind (run row20987Orientation.signs 14 0x7364764063402130607232b0b37076406072703232b0b370b2707640)) = box20987_5_gram11_run0 := by decide +kernel

private theorem box20987_5_gram11_run : box20987_5_gram9_right.bind (run row20987Orientation.signs 14 0x7364764063402130607232b0b37076406072703232b0b370b2707640) = box20987_5_gram11_run0 :=
  box20987_5_gram11_run0_eq

private def box20987_5_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_5_gram11_run0 0 0 0 11 (42757875238270) false).map Grid.toRows)
private def box20987_5_gram11_left : Option (Grid 12) := box20987_5_gram11_leftRows.map Grid.ofRows
private theorem box20987_5_gram11_left_eq : splitChild? row20987Orientation.signs box20987_5_gram11_run0 0 0 0 11 (42757875238270) false = box20987_5_gram11_left := by decide +kernel

private def box20987_5_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_5_gram11_run0 0 0 0 11 (42757875238270) true).map Grid.toRows)
private def box20987_5_gram11_right : Option (Grid 12) := box20987_5_gram11_rightRows.map Grid.ofRows
private theorem box20987_5_gram11_right_eq : splitChild? row20987Orientation.signs box20987_5_gram11_run0 0 0 0 11 (42757875238270) true = box20987_5_gram11_right := by decide +kernel

private def box20987_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_5_gram11_left.bind (run row20987Orientation.signs 11 0x75b997537532935132b093b891b5b532b370b270b130))).map Grid.toRows)
private def box20987_5_gram12_run0 : Option (Grid 12) := box20987_5_gram12_run0Rows.map Grid.ofRows
private theorem box20987_5_gram12_run0_eq : (box20987_5_gram11_left.bind (run row20987Orientation.signs 11 0x75b997537532935132b093b891b5b532b370b270b130)) = box20987_5_gram12_run0 := by decide +kernel

private theorem box20987_5_gram12_run : box20987_5_gram11_left.bind (run row20987Orientation.signs 11 0x75b997537532935132b093b891b5b532b370b270b130) = box20987_5_gram12_run0 :=
  box20987_5_gram12_run0_eq

def box20987_5_gram12 : Tree 12 := .close 11 0x75b997537532935132b093b891b5b532b370b270b130
private theorem box20987_5_gram12_checked : box20987_5_gram12.checkToFrom row20987Orientation.signs (fun _ => false) box20987_5_gram11_left = true :=
  Tree.checkToFrom_close_eq box20987_5_gram12_run (by decide +kernel)

private def box20987_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_5_gram11_right.bind (run row20987Orientation.signs 21 0x905191b5917587b3b573b532753297b1b270714091b5703232b0b370b5327132703232b0b270b430b130))).map Grid.toRows)
private def box20987_5_gram13_run0 : Option (Grid 12) := box20987_5_gram13_run0Rows.map Grid.ofRows
private theorem box20987_5_gram13_run0_eq : (box20987_5_gram11_right.bind (run row20987Orientation.signs 21 0x905191b5917587b3b573b532753297b1b270714091b5703232b0b370b5327132703232b0b270b430b130)) = box20987_5_gram13_run0 := by decide +kernel

private theorem box20987_5_gram13_run : box20987_5_gram11_right.bind (run row20987Orientation.signs 21 0x905191b5917587b3b573b532753297b1b270714091b5703232b0b370b5327132703232b0b270b430b130) = box20987_5_gram13_run0 :=
  box20987_5_gram13_run0_eq

private def box20987_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_5_gram13_run0 0 0 0 7 (118455534601190) false).map Grid.toRows)
private def box20987_5_gram13_left : Option (Grid 12) := box20987_5_gram13_leftRows.map Grid.ofRows
private theorem box20987_5_gram13_left_eq : splitChild? row20987Orientation.signs box20987_5_gram13_run0 0 0 0 7 (118455534601190) false = box20987_5_gram13_left := by decide +kernel

private def box20987_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_5_gram13_run0 0 0 0 7 (118455534601190) true).map Grid.toRows)
private def box20987_5_gram13_right : Option (Grid 12) := box20987_5_gram13_rightRows.map Grid.ofRows
private theorem box20987_5_gram13_right_eq : splitChild? row20987Orientation.signs box20987_5_gram13_run0 0 0 0 7 (118455534601190) true = box20987_5_gram13_right := by decide +kernel

private def box20987_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_5_gram13_left.bind (run row20987Orientation.signs 13 0x53b993b8937593b4753297b194b198715371b470b37073407140))).map Grid.toRows)
private def box20987_5_gram14_run0 : Option (Grid 12) := box20987_5_gram14_run0Rows.map Grid.ofRows
private theorem box20987_5_gram14_run0_eq : (box20987_5_gram13_left.bind (run row20987Orientation.signs 13 0x53b993b8937593b4753297b194b198715371b470b37073407140)) = box20987_5_gram14_run0 := by decide +kernel

private theorem box20987_5_gram14_run : box20987_5_gram13_left.bind (run row20987Orientation.signs 13 0x53b993b8937593b4753297b194b198715371b470b37073407140) = box20987_5_gram14_run0 :=
  box20987_5_gram14_run0_eq

def box20987_5_gram14 : Tree 12 := .close 13 0x53b993b8937593b4753297b194b198715371b470b37073407140
private theorem box20987_5_gram14_checked : box20987_5_gram14.checkToFrom row20987Orientation.signs (fun _ => false) box20987_5_gram13_left = true :=
  Tree.checkToFrom_close_eq box20987_5_gram14_run (by decide +kernel)

private def box20987_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_5_gram13_right.bind (run row20987Orientation.signs 32 0x93a69675a37593756574736497b3a783a7638753937153716521936096407640634061402130a5b985b993b890b794b591b5947521736072b5327532703297b1987165715471537132b0b470b370b270764071407320))).map Grid.toRows)
private def box20987_5_gram15_run0 : Option (Grid 12) := box20987_5_gram15_run0Rows.map Grid.ofRows
private theorem box20987_5_gram15_run0_eq : (box20987_5_gram13_right.bind (run row20987Orientation.signs 32 0x93a69675a37593756574736497b3a783a7638753937153716521936096407640634061402130a5b985b993b890b794b591b5947521736072b5327532703297b1987165715471537132b0b470b370b270764071407320)) = box20987_5_gram15_run0 := by decide +kernel

private def box20987_5_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_5_gram15_run0.bind (run row20987Orientation.signs 11 0x93a69675a37593756574736497b3a783a76387539371))).map Grid.toRows)
private def box20987_5_gram15_run32 : Option (Grid 12) := box20987_5_gram15_run32Rows.map Grid.ofRows
private theorem box20987_5_gram15_run32_eq : (box20987_5_gram15_run0.bind (run row20987Orientation.signs 11 0x93a69675a37593756574736497b3a783a76387539371)) = box20987_5_gram15_run32 := by decide +kernel

private theorem box20987_5_gram15_run : box20987_5_gram13_right.bind (run row20987Orientation.signs 43 0x93a69675a37593756574736497b3a783a7638753937153716521936096407640634061402130a5b985b993b890b794b591b5947521736072b5327532703297b1987165715471537132b0b470b370b270764071407320) = box20987_5_gram15_run32 :=
  run_from_eq row20987Orientation.signs 32 11 0x93a69675a37593756574736497b3a783a7638753937153716521936096407640634061402130a5b985b993b890b794b591b5947521736072b5327532703297b1987165715471537132b0b470b370b270764071407320 box20987_5_gram15_run0_eq (box20987_5_gram15_run32_eq)

def box20987_5_gram15 : Tree 12 := .close 43 0x93a69675a37593756574736497b3a783a7638753937153716521936096407640634061402130a5b985b993b890b794b591b5947521736072b5327532703297b1987165715471537132b0b470b370b270764071407320
private theorem box20987_5_gram15_checked : box20987_5_gram15.checkToFrom row20987Orientation.signs (fun _ => false) box20987_5_gram13_right = true :=
  Tree.checkToFrom_close_eq box20987_5_gram15_run (by decide +kernel)

def box20987_5_gram13 : Tree 12 := .split 21 0x905191b5917587b3b573b532753297b1b270714091b5703232b0b370b5327132703232b0b270b430b130 0 7 (118455534601190) box20987_5_gram14 box20987_5_gram15
private theorem box20987_5_gram13_checked : box20987_5_gram13.checkToFrom row20987Orientation.signs (fun _ => false) box20987_5_gram11_right = true :=
  Tree.checkToFrom_split_eq box20987_5_gram13_run box20987_5_gram13_left_eq box20987_5_gram13_right_eq box20987_5_gram14_checked box20987_5_gram15_checked

def box20987_5_gram11 : Tree 12 := .split 14 0x7364764063402130607232b0b37076406072703232b0b370b2707640 0 11 (42757875238270) box20987_5_gram12 box20987_5_gram13
private theorem box20987_5_gram11_checked : box20987_5_gram11.checkToFrom row20987Orientation.signs (fun _ => false) box20987_5_gram9_right = true :=
  Tree.checkToFrom_split_eq box20987_5_gram11_run box20987_5_gram11_left_eq box20987_5_gram11_right_eq box20987_5_gram12_checked box20987_5_gram13_checked

def box20987_5_gram9 : Tree 12 := .split 0 0x0 0 7 (106823034835555) box20987_5_gram10 box20987_5_gram11
private theorem box20987_5_gram9_checked : box20987_5_gram9.checkToFrom row20987Orientation.signs (fun _ => false) box20987_5_gram5_right = true :=
  Tree.checkToFrom_split_eq box20987_5_gram9_run box20987_5_gram9_left_eq box20987_5_gram9_right_eq box20987_5_gram10_checked box20987_5_gram11_checked

def box20987_5_gram5 : Tree 12 := .split 0 0x0 0 11 (24619764926291) box20987_5_gram6 box20987_5_gram9
private theorem box20987_5_gram5_checked : box20987_5_gram5.checkToFrom row20987Orientation.signs (fun _ => false) box20987_5_gram3_right = true :=
  Tree.checkToFrom_split_eq box20987_5_gram5_run box20987_5_gram5_left_eq box20987_5_gram5_right_eq box20987_5_gram6_checked box20987_5_gram9_checked

def box20987_5_gram3 : Tree 12 := .split 0 0x0 0 7 (81113173487890) box20987_5_gram4 box20987_5_gram5
private theorem box20987_5_gram3_checked : box20987_5_gram3.checkToFrom row20987Orientation.signs (fun _ => false) box20987_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box20987_5_gram3_run box20987_5_gram3_left_eq box20987_5_gram3_right_eq box20987_5_gram4_checked box20987_5_gram5_checked

def box20987_5_gram1 : Tree 12 := .split 16 0x54107032502121303210215321303210215321303210215321303210b0732153 0 11 (-11656455697668) box20987_5_gram2 box20987_5_gram3
theorem box20987_5_gram1_checked : box20987_5_gram1.checkToFrom row20987Orientation.signs (fun _ => false) box20987_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box20987_5_gram1_run box20987_5_gram1_left_eq box20987_5_gram1_right_eq box20987_5_gram2_checked box20987_5_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
