module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box01.Bounds

/-! # Gram checks for row 20987 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box20987_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_1_gram0_left.bind (run row20987Orientation.signs 15 0xb07354107054502121305410321021537032502121303210215321303210))).map Grid.toRows)
private def box20987_1_gram1_run0 : Option (Grid 12) := box20987_1_gram1_run0Rows.map Grid.ofRows
private theorem box20987_1_gram1_run0_eq : (box20987_1_gram0_left.bind (run row20987Orientation.signs 15 0xb07354107054502121305410321021537032502121303210215321303210)) = box20987_1_gram1_run0 := by decide +kernel

private theorem box20987_1_gram1_run : box20987_1_gram0_left.bind (run row20987Orientation.signs 15 0xb07354107054502121305410321021537032502121303210215321303210) = box20987_1_gram1_run0 :=
  box20987_1_gram1_run0_eq

private def box20987_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_1_gram1_run0 0 0 0 11 (-11581491767482) false).map Grid.toRows)
private def box20987_1_gram1_left : Option (Grid 12) := box20987_1_gram1_leftRows.map Grid.ofRows
private theorem box20987_1_gram1_left_eq : splitChild? row20987Orientation.signs box20987_1_gram1_run0 0 0 0 11 (-11581491767482) false = box20987_1_gram1_left := by decide +kernel

private def box20987_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_1_gram1_run0 0 0 0 11 (-11581491767482) true).map Grid.toRows)
private def box20987_1_gram1_right : Option (Grid 12) := box20987_1_gram1_rightRows.map Grid.ofRows
private theorem box20987_1_gram1_right_eq : splitChild? row20987Orientation.signs box20987_1_gram1_run0 0 0 0 11 (-11581491767482) true = box20987_1_gram1_right := by decide +kernel

private def box20987_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_1_gram1_left.bind (run row20987Orientation.signs 3 0x75b9b540b430))).map Grid.toRows)
private def box20987_1_gram2_run0 : Option (Grid 12) := box20987_1_gram2_run0Rows.map Grid.ofRows
private theorem box20987_1_gram2_run0_eq : (box20987_1_gram1_left.bind (run row20987Orientation.signs 3 0x75b9b540b430)) = box20987_1_gram2_run0 := by decide +kernel

private theorem box20987_1_gram2_run : box20987_1_gram1_left.bind (run row20987Orientation.signs 3 0x75b9b540b430) = box20987_1_gram2_run0 :=
  box20987_1_gram2_run0_eq

def box20987_1_gram2 : Tree 12 := .close 3 0x75b9b540b430
private theorem box20987_1_gram2_checked : box20987_1_gram2.checkToFrom row20987Orientation.signs (fun _ => false) box20987_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box20987_1_gram2_run (by decide +kernel)

private theorem box20987_1_gram3_run : box20987_1_gram1_right.bind (run row20987Orientation.signs 0 0x0) = box20987_1_gram1_right :=
  run_from_zero row20987Orientation.signs 0 box20987_1_gram1_right

private def box20987_1_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_1_gram1_right 0 0 0 7 (87636870130597) false).map Grid.toRows)
private def box20987_1_gram3_left : Option (Grid 12) := box20987_1_gram3_leftRows.map Grid.ofRows
private theorem box20987_1_gram3_left_eq : splitChild? row20987Orientation.signs box20987_1_gram1_right 0 0 0 7 (87636870130597) false = box20987_1_gram3_left := by decide +kernel

private def box20987_1_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_1_gram1_right 0 0 0 7 (87636870130597) true).map Grid.toRows)
private def box20987_1_gram3_right : Option (Grid 12) := box20987_1_gram3_rightRows.map Grid.ofRows
private theorem box20987_1_gram3_right_eq : splitChild? row20987Orientation.signs box20987_1_gram1_right 0 0 0 7 (87636870130597) true = box20987_1_gram3_right := by decide +kernel

private def box20987_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_1_gram3_left.bind (run row20987Orientation.signs 5 0x75317540734071407130))).map Grid.toRows)
private def box20987_1_gram4_run0 : Option (Grid 12) := box20987_1_gram4_run0Rows.map Grid.ofRows
private theorem box20987_1_gram4_run0_eq : (box20987_1_gram3_left.bind (run row20987Orientation.signs 5 0x75317540734071407130)) = box20987_1_gram4_run0 := by decide +kernel

private theorem box20987_1_gram4_run : box20987_1_gram3_left.bind (run row20987Orientation.signs 5 0x75317540734071407130) = box20987_1_gram4_run0 :=
  box20987_1_gram4_run0_eq

def box20987_1_gram4 : Tree 12 := .close 5 0x75317540734071407130
private theorem box20987_1_gram4_checked : box20987_1_gram4.checkToFrom row20987Orientation.signs (fun _ => false) box20987_1_gram3_left = true :=
  Tree.checkToFrom_close_eq box20987_1_gram4_run (by decide +kernel)

private def box20987_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_1_gram3_right.bind (run row20987Orientation.signs 4 0xb5737364b3707640))).map Grid.toRows)
private def box20987_1_gram5_run0 : Option (Grid 12) := box20987_1_gram5_run0Rows.map Grid.ofRows
private theorem box20987_1_gram5_run0_eq : (box20987_1_gram3_right.bind (run row20987Orientation.signs 4 0xb5737364b3707640)) = box20987_1_gram5_run0 := by decide +kernel

private theorem box20987_1_gram5_run : box20987_1_gram3_right.bind (run row20987Orientation.signs 4 0xb5737364b3707640) = box20987_1_gram5_run0 :=
  box20987_1_gram5_run0_eq

private def box20987_1_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_1_gram5_run0 0 0 0 11 (24436062634592) false).map Grid.toRows)
private def box20987_1_gram5_left : Option (Grid 12) := box20987_1_gram5_leftRows.map Grid.ofRows
private theorem box20987_1_gram5_left_eq : splitChild? row20987Orientation.signs box20987_1_gram5_run0 0 0 0 11 (24436062634592) false = box20987_1_gram5_left := by decide +kernel

private def box20987_1_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_1_gram5_run0 0 0 0 11 (24436062634592) true).map Grid.toRows)
private def box20987_1_gram5_right : Option (Grid 12) := box20987_1_gram5_rightRows.map Grid.ofRows
private theorem box20987_1_gram5_right_eq : splitChild? row20987Orientation.signs box20987_1_gram5_run0 0 0 0 11 (24436062634592) true = box20987_1_gram5_right := by decide +kernel

private def box20987_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_1_gram5_left.bind (run row20987Orientation.signs 7 0x935193b891b5b370b540b430b130))).map Grid.toRows)
private def box20987_1_gram6_run0 : Option (Grid 12) := box20987_1_gram6_run0Rows.map Grid.ofRows
private theorem box20987_1_gram6_run0_eq : (box20987_1_gram5_left.bind (run row20987Orientation.signs 7 0x935193b891b5b370b540b430b130)) = box20987_1_gram6_run0 := by decide +kernel

private theorem box20987_1_gram6_run : box20987_1_gram5_left.bind (run row20987Orientation.signs 7 0x935193b891b5b370b540b430b130) = box20987_1_gram6_run0 :=
  box20987_1_gram6_run0_eq

private def box20987_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_1_gram6_run0 0 0 0 7 (110991689745164) false).map Grid.toRows)
private def box20987_1_gram6_left : Option (Grid 12) := box20987_1_gram6_leftRows.map Grid.ofRows
private theorem box20987_1_gram6_left_eq : splitChild? row20987Orientation.signs box20987_1_gram6_run0 0 0 0 7 (110991689745164) false = box20987_1_gram6_left := by decide +kernel

private def box20987_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_1_gram6_run0 0 0 0 7 (110991689745164) true).map Grid.toRows)
private def box20987_1_gram6_right : Option (Grid 12) := box20987_1_gram6_rightRows.map Grid.ofRows
private theorem box20987_1_gram6_right_eq : splitChild? row20987Orientation.signs box20987_1_gram6_run0 0 0 0 7 (110991689745164) true = box20987_1_gram6_right := by decide +kernel

private def box20987_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_1_gram6_left.bind (run row20987Orientation.signs 8 0x75b99753753253713270734071407130))).map Grid.toRows)
private def box20987_1_gram7_run0 : Option (Grid 12) := box20987_1_gram7_run0Rows.map Grid.ofRows
private theorem box20987_1_gram7_run0_eq : (box20987_1_gram6_left.bind (run row20987Orientation.signs 8 0x75b99753753253713270734071407130)) = box20987_1_gram7_run0 := by decide +kernel

private theorem box20987_1_gram7_run : box20987_1_gram6_left.bind (run row20987Orientation.signs 8 0x75b99753753253713270734071407130) = box20987_1_gram7_run0 :=
  box20987_1_gram7_run0_eq

def box20987_1_gram7 : Tree 12 := .close 8 0x75b99753753253713270734071407130
private theorem box20987_1_gram7_checked : box20987_1_gram7.checkToFrom row20987Orientation.signs (fun _ => false) box20987_1_gram6_left = true :=
  Tree.checkToFrom_close_eq box20987_1_gram7_run (by decide +kernel)

private def box20987_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_1_gram6_right.bind (run row20987Orientation.signs 22 0x51b991b7b59797b591b5b5739753713293517140b130213075b993b891b5b573b073753232b0b370b2707340))).map Grid.toRows)
private def box20987_1_gram8_run0 : Option (Grid 12) := box20987_1_gram8_run0Rows.map Grid.ofRows
private theorem box20987_1_gram8_run0_eq : (box20987_1_gram6_right.bind (run row20987Orientation.signs 22 0x51b991b7b59797b591b5b5739753713293517140b130213075b993b891b5b573b073753232b0b370b2707340)) = box20987_1_gram8_run0 := by decide +kernel

private theorem box20987_1_gram8_run : box20987_1_gram6_right.bind (run row20987Orientation.signs 22 0x51b991b7b59797b591b5b5739753713293517140b130213075b993b891b5b573b073753232b0b370b2707340) = box20987_1_gram8_run0 :=
  box20987_1_gram8_run0_eq

def box20987_1_gram8 : Tree 12 := .close 22 0x51b991b7b59797b591b5b5739753713293517140b130213075b993b891b5b573b073753232b0b370b2707340
private theorem box20987_1_gram8_checked : box20987_1_gram8.checkToFrom row20987Orientation.signs (fun _ => false) box20987_1_gram6_right = true :=
  Tree.checkToFrom_close_eq box20987_1_gram8_run (by decide +kernel)

def box20987_1_gram6 : Tree 12 := .split 7 0x935193b891b5b370b540b430b130 0 7 (110991689745164) box20987_1_gram7 box20987_1_gram8
private theorem box20987_1_gram6_checked : box20987_1_gram6.checkToFrom row20987Orientation.signs (fun _ => false) box20987_1_gram5_left = true :=
  Tree.checkToFrom_split_eq box20987_1_gram6_run box20987_1_gram6_left_eq box20987_1_gram6_right_eq box20987_1_gram7_checked box20987_1_gram8_checked

private theorem box20987_1_gram9_run : box20987_1_gram5_right.bind (run row20987Orientation.signs 0 0x0) = box20987_1_gram5_right :=
  run_from_zero row20987Orientation.signs 0 box20987_1_gram5_right

private def box20987_1_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_1_gram5_right 0 0 0 7 (110991689745164) false).map Grid.toRows)
private def box20987_1_gram9_left : Option (Grid 12) := box20987_1_gram9_leftRows.map Grid.ofRows
private theorem box20987_1_gram9_left_eq : splitChild? row20987Orientation.signs box20987_1_gram5_right 0 0 0 7 (110991689745164) false = box20987_1_gram9_left := by decide +kernel

private def box20987_1_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_1_gram5_right 0 0 0 7 (110991689745164) true).map Grid.toRows)
private def box20987_1_gram9_right : Option (Grid 12) := box20987_1_gram9_rightRows.map Grid.ofRows
private theorem box20987_1_gram9_right_eq : splitChild? row20987Orientation.signs box20987_1_gram5_right 0 0 0 7 (110991689745164) true = box20987_1_gram9_right := by decide +kernel

private def box20987_1_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_1_gram9_left.bind (run row20987Orientation.signs 30 0x53b993b8937593b497b194b198715371b340b14097b591b5b4759175b574735471545470b5407540b140b1305410507487b37541b470734071407130))).map Grid.toRows)
private def box20987_1_gram10_run0 : Option (Grid 12) := box20987_1_gram10_run0Rows.map Grid.ofRows
private theorem box20987_1_gram10_run0_eq : (box20987_1_gram9_left.bind (run row20987Orientation.signs 30 0x53b993b8937593b497b194b198715371b340b14097b591b5b4759175b574735471545470b5407540b140b1305410507487b37541b470734071407130)) = box20987_1_gram10_run0 := by decide +kernel

private theorem box20987_1_gram10_run : box20987_1_gram9_left.bind (run row20987Orientation.signs 30 0x53b993b8937593b497b194b198715371b340b14097b591b5b4759175b574735471545470b5407540b140b1305410507487b37541b470734071407130) = box20987_1_gram10_run0 :=
  box20987_1_gram10_run0_eq

def box20987_1_gram10 : Tree 12 := .close 30 0x53b993b8937593b497b194b198715371b340b14097b591b5b4759175b574735471545470b5407540b140b1305410507487b37541b470734071407130
private theorem box20987_1_gram10_checked : box20987_1_gram10.checkToFrom row20987Orientation.signs (fun _ => false) box20987_1_gram9_left = true :=
  Tree.checkToFrom_close_eq box20987_1_gram10_run (by decide +kernel)

private def box20987_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_1_gram9_right.bind (run row20987Orientation.signs 10 0x713093b87364703232b0b370b270764063406072))).map Grid.toRows)
private def box20987_1_gram11_run0 : Option (Grid 12) := box20987_1_gram11_run0Rows.map Grid.ofRows
private theorem box20987_1_gram11_run0_eq : (box20987_1_gram9_right.bind (run row20987Orientation.signs 10 0x713093b87364703232b0b370b270764063406072)) = box20987_1_gram11_run0 := by decide +kernel

private theorem box20987_1_gram11_run : box20987_1_gram9_right.bind (run row20987Orientation.signs 10 0x713093b87364703232b0b370b270764063406072) = box20987_1_gram11_run0 :=
  box20987_1_gram11_run0_eq

private def box20987_1_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_1_gram11_run0 0 0 0 11 (42444839835629) false).map Grid.toRows)
private def box20987_1_gram11_left : Option (Grid 12) := box20987_1_gram11_leftRows.map Grid.ofRows
private theorem box20987_1_gram11_left_eq : splitChild? row20987Orientation.signs box20987_1_gram11_run0 0 0 0 11 (42444839835629) false = box20987_1_gram11_left := by decide +kernel

private def box20987_1_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_1_gram11_run0 0 0 0 11 (42444839835629) true).map Grid.toRows)
private def box20987_1_gram11_right : Option (Grid 12) := box20987_1_gram11_rightRows.map Grid.ofRows
private theorem box20987_1_gram11_right_eq : splitChild? row20987Orientation.signs box20987_1_gram11_run0 0 0 0 11 (42444839835629) true = box20987_1_gram11_right := by decide +kernel

private def box20987_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_1_gram11_left.bind (run row20987Orientation.signs 15 0x51b991b79753753297b19351714093b891b5b532703232b0b370b270b130))).map Grid.toRows)
private def box20987_1_gram12_run0 : Option (Grid 12) := box20987_1_gram12_run0Rows.map Grid.ofRows
private theorem box20987_1_gram12_run0_eq : (box20987_1_gram11_left.bind (run row20987Orientation.signs 15 0x51b991b79753753297b19351714093b891b5b532703232b0b370b270b130)) = box20987_1_gram12_run0 := by decide +kernel

private theorem box20987_1_gram12_run : box20987_1_gram11_left.bind (run row20987Orientation.signs 15 0x51b991b79753753297b19351714093b891b5b532703232b0b370b270b130) = box20987_1_gram12_run0 :=
  box20987_1_gram12_run0_eq

def box20987_1_gram12 : Tree 12 := .close 15 0x51b991b79753753297b19351714093b891b5b532703232b0b370b270b130
private theorem box20987_1_gram12_checked : box20987_1_gram12.checkToFrom row20987Orientation.signs (fun _ => false) box20987_1_gram11_left = true :=
  Tree.checkToFrom_close_eq box20987_1_gram12_run (by decide +kernel)

private def box20987_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_1_gram11_right.bind (run row20987Orientation.signs 9 0x75b997537532935191b5b53232b0b270b130))).map Grid.toRows)
private def box20987_1_gram13_run0 : Option (Grid 12) := box20987_1_gram13_run0Rows.map Grid.ofRows
private theorem box20987_1_gram13_run0_eq : (box20987_1_gram11_right.bind (run row20987Orientation.signs 9 0x75b997537532935191b5b53232b0b270b130)) = box20987_1_gram13_run0 := by decide +kernel

private theorem box20987_1_gram13_run : box20987_1_gram11_right.bind (run row20987Orientation.signs 9 0x75b997537532935191b5b53232b0b270b130) = box20987_1_gram13_run0 :=
  box20987_1_gram13_run0_eq

def box20987_1_gram13 : Tree 12 := .close 9 0x75b997537532935191b5b53232b0b270b130
private theorem box20987_1_gram13_checked : box20987_1_gram13.checkToFrom row20987Orientation.signs (fun _ => false) box20987_1_gram11_right = true :=
  Tree.checkToFrom_close_eq box20987_1_gram13_run (by decide +kernel)

def box20987_1_gram11 : Tree 12 := .split 10 0x713093b87364703232b0b370b270764063406072 0 11 (42444839835629) box20987_1_gram12 box20987_1_gram13
private theorem box20987_1_gram11_checked : box20987_1_gram11.checkToFrom row20987Orientation.signs (fun _ => false) box20987_1_gram9_right = true :=
  Tree.checkToFrom_split_eq box20987_1_gram11_run box20987_1_gram11_left_eq box20987_1_gram11_right_eq box20987_1_gram12_checked box20987_1_gram13_checked

def box20987_1_gram9 : Tree 12 := .split 0 0x0 0 7 (110991689745164) box20987_1_gram10 box20987_1_gram11
private theorem box20987_1_gram9_checked : box20987_1_gram9.checkToFrom row20987Orientation.signs (fun _ => false) box20987_1_gram5_right = true :=
  Tree.checkToFrom_split_eq box20987_1_gram9_run box20987_1_gram9_left_eq box20987_1_gram9_right_eq box20987_1_gram10_checked box20987_1_gram11_checked

def box20987_1_gram5 : Tree 12 := .split 4 0xb5737364b3707640 0 11 (24436062634592) box20987_1_gram6 box20987_1_gram9
private theorem box20987_1_gram5_checked : box20987_1_gram5.checkToFrom row20987Orientation.signs (fun _ => false) box20987_1_gram3_right = true :=
  Tree.checkToFrom_split_eq box20987_1_gram5_run box20987_1_gram5_left_eq box20987_1_gram5_right_eq box20987_1_gram6_checked box20987_1_gram9_checked

def box20987_1_gram3 : Tree 12 := .split 0 0x0 0 7 (87636870130597) box20987_1_gram4 box20987_1_gram5
private theorem box20987_1_gram3_checked : box20987_1_gram3.checkToFrom row20987Orientation.signs (fun _ => false) box20987_1_gram1_right = true :=
  Tree.checkToFrom_split_eq box20987_1_gram3_run box20987_1_gram3_left_eq box20987_1_gram3_right_eq box20987_1_gram4_checked box20987_1_gram5_checked

def box20987_1_gram1 : Tree 12 := .split 15 0xb07354107054502121305410321021537032502121303210215321303210 0 11 (-11581491767482) box20987_1_gram2 box20987_1_gram3
theorem box20987_1_gram1_checked : box20987_1_gram1.checkToFrom row20987Orientation.signs (fun _ => false) box20987_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box20987_1_gram1_run box20987_1_gram1_left_eq box20987_1_gram1_right_eq box20987_1_gram2_checked box20987_1_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
