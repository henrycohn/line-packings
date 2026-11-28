module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box02.Bounds

/-! # Gram checks for row 20987 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box20987_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_2_gram0_left.bind (run row20987Orientation.signs 16 0x70545410502121303210b0732153213032102153703221303210215321303210))).map Grid.toRows)
private def box20987_2_gram1_run0 : Option (Grid 12) := box20987_2_gram1_run0Rows.map Grid.ofRows
private theorem box20987_2_gram1_run0_eq : (box20987_2_gram0_left.bind (run row20987Orientation.signs 16 0x70545410502121303210b0732153213032102153703221303210215321303210)) = box20987_2_gram1_run0 := by decide +kernel

private theorem box20987_2_gram1_run : box20987_2_gram0_left.bind (run row20987Orientation.signs 16 0x70545410502121303210b0732153213032102153703221303210215321303210) = box20987_2_gram1_run0 :=
  box20987_2_gram1_run0_eq

private def box20987_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_2_gram1_run0 0 0 0 11 (-12135430275468) false).map Grid.toRows)
private def box20987_2_gram1_left : Option (Grid 12) := box20987_2_gram1_leftRows.map Grid.ofRows
private theorem box20987_2_gram1_left_eq : splitChild? row20987Orientation.signs box20987_2_gram1_run0 0 0 0 11 (-12135430275468) false = box20987_2_gram1_left := by decide +kernel

private def box20987_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_2_gram1_run0 0 0 0 11 (-12135430275468) true).map Grid.toRows)
private def box20987_2_gram1_right : Option (Grid 12) := box20987_2_gram1_rightRows.map Grid.ofRows
private theorem box20987_2_gram1_right_eq : splitChild? row20987Orientation.signs box20987_2_gram1_run0 0 0 0 11 (-12135430275468) true = box20987_2_gram1_right := by decide +kernel

private def box20987_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_2_gram1_left.bind (run row20987Orientation.signs 3 0x75b9b540b430))).map Grid.toRows)
private def box20987_2_gram2_run0 : Option (Grid 12) := box20987_2_gram2_run0Rows.map Grid.ofRows
private theorem box20987_2_gram2_run0_eq : (box20987_2_gram1_left.bind (run row20987Orientation.signs 3 0x75b9b540b430)) = box20987_2_gram2_run0 := by decide +kernel

private theorem box20987_2_gram2_run : box20987_2_gram1_left.bind (run row20987Orientation.signs 3 0x75b9b540b430) = box20987_2_gram2_run0 :=
  box20987_2_gram2_run0_eq

def box20987_2_gram2 : Tree 12 := .close 3 0x75b9b540b430
private theorem box20987_2_gram2_checked : box20987_2_gram2.checkToFrom row20987Orientation.signs (fun _ => false) box20987_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box20987_2_gram2_run (by decide +kernel)

private theorem box20987_2_gram3_run : box20987_2_gram1_right.bind (run row20987Orientation.signs 0 0x0) = box20987_2_gram1_right :=
  run_from_zero row20987Orientation.signs 0 box20987_2_gram1_right

private def box20987_2_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_2_gram1_right 0 0 0 7 (85750018989752) false).map Grid.toRows)
private def box20987_2_gram3_left : Option (Grid 12) := box20987_2_gram3_leftRows.map Grid.ofRows
private theorem box20987_2_gram3_left_eq : splitChild? row20987Orientation.signs box20987_2_gram1_right 0 0 0 7 (85750018989752) false = box20987_2_gram3_left := by decide +kernel

private def box20987_2_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_2_gram1_right 0 0 0 7 (85750018989752) true).map Grid.toRows)
private def box20987_2_gram3_right : Option (Grid 12) := box20987_2_gram3_rightRows.map Grid.ofRows
private theorem box20987_2_gram3_right_eq : splitChild? row20987Orientation.signs box20987_2_gram1_right 0 0 0 7 (85750018989752) true = box20987_2_gram3_right := by decide +kernel

private def box20987_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_2_gram3_left.bind (run row20987Orientation.signs 5 0x75317540734071407130))).map Grid.toRows)
private def box20987_2_gram4_run0 : Option (Grid 12) := box20987_2_gram4_run0Rows.map Grid.ofRows
private theorem box20987_2_gram4_run0_eq : (box20987_2_gram3_left.bind (run row20987Orientation.signs 5 0x75317540734071407130)) = box20987_2_gram4_run0 := by decide +kernel

private theorem box20987_2_gram4_run : box20987_2_gram3_left.bind (run row20987Orientation.signs 5 0x75317540734071407130) = box20987_2_gram4_run0 :=
  box20987_2_gram4_run0_eq

def box20987_2_gram4 : Tree 12 := .close 5 0x75317540734071407130
private theorem box20987_2_gram4_checked : box20987_2_gram4.checkToFrom row20987Orientation.signs (fun _ => false) box20987_2_gram3_left = true :=
  Tree.checkToFrom_close_eq box20987_2_gram4_run (by decide +kernel)

private def box20987_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_2_gram3_right.bind (run row20987Orientation.signs 4 0xb5737364b2707640))).map Grid.toRows)
private def box20987_2_gram5_run0 : Option (Grid 12) := box20987_2_gram5_run0Rows.map Grid.ofRows
private theorem box20987_2_gram5_run0_eq : (box20987_2_gram3_right.bind (run row20987Orientation.signs 4 0xb5737364b2707640)) = box20987_2_gram5_run0 := by decide +kernel

private theorem box20987_2_gram5_run : box20987_2_gram3_right.bind (run row20987Orientation.signs 4 0xb5737364b2707640) = box20987_2_gram5_run0 :=
  box20987_2_gram5_run0_eq

private def box20987_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_2_gram5_run0 0 0 0 11 (24036090250609) false).map Grid.toRows)
private def box20987_2_gram5_left : Option (Grid 12) := box20987_2_gram5_leftRows.map Grid.ofRows
private theorem box20987_2_gram5_left_eq : splitChild? row20987Orientation.signs box20987_2_gram5_run0 0 0 0 11 (24036090250609) false = box20987_2_gram5_left := by decide +kernel

private def box20987_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_2_gram5_run0 0 0 0 11 (24036090250609) true).map Grid.toRows)
private def box20987_2_gram5_right : Option (Grid 12) := box20987_2_gram5_rightRows.map Grid.ofRows
private theorem box20987_2_gram5_right_eq : splitChild? row20987Orientation.signs box20987_2_gram5_run0 0 0 0 11 (24036090250609) true = box20987_2_gram5_right := by decide +kernel

private def box20987_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_2_gram5_left.bind (run row20987Orientation.signs 8 0x935193b891b5b370b540b430b130b120))).map Grid.toRows)
private def box20987_2_gram6_run0 : Option (Grid 12) := box20987_2_gram6_run0Rows.map Grid.ofRows
private theorem box20987_2_gram6_run0_eq : (box20987_2_gram5_left.bind (run row20987Orientation.signs 8 0x935193b891b5b370b540b430b130b120)) = box20987_2_gram6_run0 := by decide +kernel

private theorem box20987_2_gram6_run : box20987_2_gram5_left.bind (run row20987Orientation.signs 8 0x935193b891b5b370b540b430b130b120) = box20987_2_gram6_run0 :=
  box20987_2_gram6_run0_eq

private def box20987_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_2_gram6_run0 0 0 0 7 (109817398433161) false).map Grid.toRows)
private def box20987_2_gram6_left : Option (Grid 12) := box20987_2_gram6_leftRows.map Grid.ofRows
private theorem box20987_2_gram6_left_eq : splitChild? row20987Orientation.signs box20987_2_gram6_run0 0 0 0 7 (109817398433161) false = box20987_2_gram6_left := by decide +kernel

private def box20987_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_2_gram6_run0 0 0 0 7 (109817398433161) true).map Grid.toRows)
private def box20987_2_gram6_right : Option (Grid 12) := box20987_2_gram6_rightRows.map Grid.ofRows
private theorem box20987_2_gram6_right_eq : splitChild? row20987Orientation.signs box20987_2_gram6_run0 0 0 0 7 (109817398433161) true = box20987_2_gram6_right := by decide +kernel

private def box20987_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_2_gram6_left.bind (run row20987Orientation.signs 7 0x75b9975353717541734071407130))).map Grid.toRows)
private def box20987_2_gram7_run0 : Option (Grid 12) := box20987_2_gram7_run0Rows.map Grid.ofRows
private theorem box20987_2_gram7_run0_eq : (box20987_2_gram6_left.bind (run row20987Orientation.signs 7 0x75b9975353717541734071407130)) = box20987_2_gram7_run0 := by decide +kernel

private theorem box20987_2_gram7_run : box20987_2_gram6_left.bind (run row20987Orientation.signs 7 0x75b9975353717541734071407130) = box20987_2_gram7_run0 :=
  box20987_2_gram7_run0_eq

def box20987_2_gram7 : Tree 12 := .close 7 0x75b9975353717541734071407130
private theorem box20987_2_gram7_checked : box20987_2_gram7.checkToFrom row20987Orientation.signs (fun _ => false) box20987_2_gram6_left = true :=
  Tree.checkToFrom_close_eq box20987_2_gram7_run (by decide +kernel)

private def box20987_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_2_gram6_right.bind (run row20987Orientation.signs 21 0x71b991b797b591b5b57397537532935132b07140b13093b891b5b573b273b073753273b032b0b370b270))).map Grid.toRows)
private def box20987_2_gram8_run0 : Option (Grid 12) := box20987_2_gram8_run0Rows.map Grid.ofRows
private theorem box20987_2_gram8_run0_eq : (box20987_2_gram6_right.bind (run row20987Orientation.signs 21 0x71b991b797b591b5b57397537532935132b07140b13093b891b5b573b273b073753273b032b0b370b270)) = box20987_2_gram8_run0 := by decide +kernel

private theorem box20987_2_gram8_run : box20987_2_gram6_right.bind (run row20987Orientation.signs 21 0x71b991b797b591b5b57397537532935132b07140b13093b891b5b573b273b073753273b032b0b370b270) = box20987_2_gram8_run0 :=
  box20987_2_gram8_run0_eq

def box20987_2_gram8 : Tree 12 := .close 21 0x71b991b797b591b5b57397537532935132b07140b13093b891b5b573b273b073753273b032b0b370b270
private theorem box20987_2_gram8_checked : box20987_2_gram8.checkToFrom row20987Orientation.signs (fun _ => false) box20987_2_gram6_right = true :=
  Tree.checkToFrom_close_eq box20987_2_gram8_run (by decide +kernel)

def box20987_2_gram6 : Tree 12 := .split 8 0x935193b891b5b370b540b430b130b120 0 7 (109817398433161) box20987_2_gram7 box20987_2_gram8
private theorem box20987_2_gram6_checked : box20987_2_gram6.checkToFrom row20987Orientation.signs (fun _ => false) box20987_2_gram5_left = true :=
  Tree.checkToFrom_split_eq box20987_2_gram6_run box20987_2_gram6_left_eq box20987_2_gram6_right_eq box20987_2_gram7_checked box20987_2_gram8_checked

private theorem box20987_2_gram9_run : box20987_2_gram5_right.bind (run row20987Orientation.signs 0 0x0) = box20987_2_gram5_right :=
  run_from_zero row20987Orientation.signs 0 box20987_2_gram5_right

private def box20987_2_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_2_gram5_right 0 0 0 7 (109817398433161) false).map Grid.toRows)
private def box20987_2_gram9_left : Option (Grid 12) := box20987_2_gram9_leftRows.map Grid.ofRows
private theorem box20987_2_gram9_left_eq : splitChild? row20987Orientation.signs box20987_2_gram5_right 0 0 0 7 (109817398433161) false = box20987_2_gram9_left := by decide +kernel

private def box20987_2_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_2_gram5_right 0 0 0 7 (109817398433161) true).map Grid.toRows)
private def box20987_2_gram9_right : Option (Grid 12) := box20987_2_gram9_rightRows.map Grid.ofRows
private theorem box20987_2_gram9_right_eq : splitChild? row20987Orientation.signs box20987_2_gram5_right 0 0 0 7 (109817398433161) true = box20987_2_gram9_right := by decide +kernel

private def box20987_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_2_gram9_left.bind (run row20987Orientation.signs 31 0x53b993b8937593b494b198715371b140714097b591b5b4759175b574705487b35470b5407540b340b140b1305073547153717541b470b370734071407130))).map Grid.toRows)
private def box20987_2_gram10_run0 : Option (Grid 12) := box20987_2_gram10_run0Rows.map Grid.ofRows
private theorem box20987_2_gram10_run0_eq : (box20987_2_gram9_left.bind (run row20987Orientation.signs 31 0x53b993b8937593b494b198715371b140714097b591b5b4759175b574705487b35470b5407540b340b140b1305073547153717541b470b370734071407130)) = box20987_2_gram10_run0 := by decide +kernel

private theorem box20987_2_gram10_run : box20987_2_gram9_left.bind (run row20987Orientation.signs 31 0x53b993b8937593b494b198715371b140714097b591b5b4759175b574705487b35470b5407540b340b140b1305073547153717541b470b370734071407130) = box20987_2_gram10_run0 :=
  box20987_2_gram10_run0_eq

def box20987_2_gram10 : Tree 12 := .close 31 0x53b993b8937593b494b198715371b140714097b591b5b4759175b574705487b35470b5407540b340b140b1305073547153717541b470b370734071407130
private theorem box20987_2_gram10_checked : box20987_2_gram10.checkToFrom row20987Orientation.signs (fun _ => false) box20987_2_gram9_left = true :=
  Tree.checkToFrom_close_eq box20987_2_gram10_run (by decide +kernel)

private def box20987_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_2_gram9_right.bind (run row20987Orientation.signs 8 0x71327340213093b8703232b0b370b270))).map Grid.toRows)
private def box20987_2_gram11_run0 : Option (Grid 12) := box20987_2_gram11_run0Rows.map Grid.ofRows
private theorem box20987_2_gram11_run0_eq : (box20987_2_gram9_right.bind (run row20987Orientation.signs 8 0x71327340213093b8703232b0b370b270)) = box20987_2_gram11_run0 := by decide +kernel

private theorem box20987_2_gram11_run : box20987_2_gram9_right.bind (run row20987Orientation.signs 8 0x71327340213093b8703232b0b370b270) = box20987_2_gram11_run0 :=
  box20987_2_gram11_run0_eq

private def box20987_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_2_gram11_run0 0 0 0 11 (42121850513648) false).map Grid.toRows)
private def box20987_2_gram11_left : Option (Grid 12) := box20987_2_gram11_leftRows.map Grid.ofRows
private theorem box20987_2_gram11_left_eq : splitChild? row20987Orientation.signs box20987_2_gram11_run0 0 0 0 11 (42121850513648) false = box20987_2_gram11_left := by decide +kernel

private def box20987_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_2_gram11_run0 0 0 0 11 (42121850513648) true).map Grid.toRows)
private def box20987_2_gram11_right : Option (Grid 12) := box20987_2_gram11_rightRows.map Grid.ofRows
private theorem box20987_2_gram11_right_eq : splitChild? row20987Orientation.signs box20987_2_gram11_run0 0 0 0 11 (42121850513648) true = box20987_2_gram11_right := by decide +kernel

private def box20987_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_2_gram11_left.bind (run row20987Orientation.signs 21 0x51b991b791b59753b53297b19351b3707140b13093b891b59175b273b5327532703232b0b370b270b130))).map Grid.toRows)
private def box20987_2_gram12_run0 : Option (Grid 12) := box20987_2_gram12_run0Rows.map Grid.ofRows
private theorem box20987_2_gram12_run0_eq : (box20987_2_gram11_left.bind (run row20987Orientation.signs 21 0x51b991b791b59753b53297b19351b3707140b13093b891b59175b273b5327532703232b0b370b270b130)) = box20987_2_gram12_run0 := by decide +kernel

private theorem box20987_2_gram12_run : box20987_2_gram11_left.bind (run row20987Orientation.signs 21 0x51b991b791b59753b53297b19351b3707140b13093b891b59175b273b5327532703232b0b370b270b130) = box20987_2_gram12_run0 :=
  box20987_2_gram12_run0_eq

def box20987_2_gram12 : Tree 12 := .close 21 0x51b991b791b59753b53297b19351b3707140b13093b891b59175b273b5327532703232b0b370b270b130
private theorem box20987_2_gram12_checked : box20987_2_gram12.checkToFrom row20987Orientation.signs (fun _ => false) box20987_2_gram11_left = true :=
  Tree.checkToFrom_close_eq box20987_2_gram12_run (by decide +kernel)

private def box20987_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_2_gram11_right.bind (run row20987Orientation.signs 11 0x75b99753b5327532935132b0b37091b5b532b270b130))).map Grid.toRows)
private def box20987_2_gram13_run0 : Option (Grid 12) := box20987_2_gram13_run0Rows.map Grid.ofRows
private theorem box20987_2_gram13_run0_eq : (box20987_2_gram11_right.bind (run row20987Orientation.signs 11 0x75b99753b5327532935132b0b37091b5b532b270b130)) = box20987_2_gram13_run0 := by decide +kernel

private theorem box20987_2_gram13_run : box20987_2_gram11_right.bind (run row20987Orientation.signs 11 0x75b99753b5327532935132b0b37091b5b532b270b130) = box20987_2_gram13_run0 :=
  box20987_2_gram13_run0_eq

def box20987_2_gram13 : Tree 12 := .close 11 0x75b99753b5327532935132b0b37091b5b532b270b130
private theorem box20987_2_gram13_checked : box20987_2_gram13.checkToFrom row20987Orientation.signs (fun _ => false) box20987_2_gram11_right = true :=
  Tree.checkToFrom_close_eq box20987_2_gram13_run (by decide +kernel)

def box20987_2_gram11 : Tree 12 := .split 8 0x71327340213093b8703232b0b370b270 0 11 (42121850513648) box20987_2_gram12 box20987_2_gram13
private theorem box20987_2_gram11_checked : box20987_2_gram11.checkToFrom row20987Orientation.signs (fun _ => false) box20987_2_gram9_right = true :=
  Tree.checkToFrom_split_eq box20987_2_gram11_run box20987_2_gram11_left_eq box20987_2_gram11_right_eq box20987_2_gram12_checked box20987_2_gram13_checked

def box20987_2_gram9 : Tree 12 := .split 0 0x0 0 7 (109817398433161) box20987_2_gram10 box20987_2_gram11
private theorem box20987_2_gram9_checked : box20987_2_gram9.checkToFrom row20987Orientation.signs (fun _ => false) box20987_2_gram5_right = true :=
  Tree.checkToFrom_split_eq box20987_2_gram9_run box20987_2_gram9_left_eq box20987_2_gram9_right_eq box20987_2_gram10_checked box20987_2_gram11_checked

def box20987_2_gram5 : Tree 12 := .split 4 0xb5737364b2707640 0 11 (24036090250609) box20987_2_gram6 box20987_2_gram9
private theorem box20987_2_gram5_checked : box20987_2_gram5.checkToFrom row20987Orientation.signs (fun _ => false) box20987_2_gram3_right = true :=
  Tree.checkToFrom_split_eq box20987_2_gram5_run box20987_2_gram5_left_eq box20987_2_gram5_right_eq box20987_2_gram6_checked box20987_2_gram9_checked

def box20987_2_gram3 : Tree 12 := .split 0 0x0 0 7 (85750018989752) box20987_2_gram4 box20987_2_gram5
private theorem box20987_2_gram3_checked : box20987_2_gram3.checkToFrom row20987Orientation.signs (fun _ => false) box20987_2_gram1_right = true :=
  Tree.checkToFrom_split_eq box20987_2_gram3_run box20987_2_gram3_left_eq box20987_2_gram3_right_eq box20987_2_gram4_checked box20987_2_gram5_checked

def box20987_2_gram1 : Tree 12 := .split 16 0x70545410502121303210b0732153213032102153703221303210215321303210 0 11 (-12135430275468) box20987_2_gram2 box20987_2_gram3
theorem box20987_2_gram1_checked : box20987_2_gram1.checkToFrom row20987Orientation.signs (fun _ => false) box20987_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box20987_2_gram1_run box20987_2_gram1_left_eq box20987_2_gram1_right_eq box20987_2_gram2_checked box20987_2_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
