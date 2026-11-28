module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box00.Bounds

/-! # Gram checks for row 20987 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box20987_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_0_gram0_left.bind (run row20987Orientation.signs 18 0x5410b0737032502121303210705421532130541032102153502121303210215321303210))).map Grid.toRows)
private def box20987_0_gram1_run0 : Option (Grid 12) := box20987_0_gram1_run0Rows.map Grid.ofRows
private theorem box20987_0_gram1_run0_eq : (box20987_0_gram0_left.bind (run row20987Orientation.signs 18 0x5410b0737032502121303210705421532130541032102153502121303210215321303210)) = box20987_0_gram1_run0 := by decide +kernel

private theorem box20987_0_gram1_run : box20987_0_gram0_left.bind (run row20987Orientation.signs 18 0x5410b0737032502121303210705421532130541032102153502121303210215321303210) = box20987_0_gram1_run0 :=
  box20987_0_gram1_run0_eq

private def box20987_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_0_gram1_run0 0 0 0 11 (-11004472302125) false).map Grid.toRows)
private def box20987_0_gram1_left : Option (Grid 12) := box20987_0_gram1_leftRows.map Grid.ofRows
private theorem box20987_0_gram1_left_eq : splitChild? row20987Orientation.signs box20987_0_gram1_run0 0 0 0 11 (-11004472302125) false = box20987_0_gram1_left := by decide +kernel

private def box20987_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_0_gram1_run0 0 0 0 11 (-11004472302125) true).map Grid.toRows)
private def box20987_0_gram1_right : Option (Grid 12) := box20987_0_gram1_rightRows.map Grid.ofRows
private theorem box20987_0_gram1_right_eq : splitChild? row20987Orientation.signs box20987_0_gram1_run0 0 0 0 11 (-11004472302125) true = box20987_0_gram1_right := by decide +kernel

private def box20987_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_0_gram1_left.bind (run row20987Orientation.signs 3 0x75b9b540b430))).map Grid.toRows)
private def box20987_0_gram2_run0 : Option (Grid 12) := box20987_0_gram2_run0Rows.map Grid.ofRows
private theorem box20987_0_gram2_run0_eq : (box20987_0_gram1_left.bind (run row20987Orientation.signs 3 0x75b9b540b430)) = box20987_0_gram2_run0 := by decide +kernel

private theorem box20987_0_gram2_run : box20987_0_gram1_left.bind (run row20987Orientation.signs 3 0x75b9b540b430) = box20987_0_gram2_run0 :=
  box20987_0_gram2_run0_eq

def box20987_0_gram2 : Tree 12 := .close 3 0x75b9b540b430
private theorem box20987_0_gram2_checked : box20987_0_gram2.checkToFrom row20987Orientation.signs (fun _ => false) box20987_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box20987_0_gram2_run (by decide +kernel)

private theorem box20987_0_gram3_run : box20987_0_gram1_right.bind (run row20987Orientation.signs 0 0x0) = box20987_0_gram1_right :=
  run_from_zero row20987Orientation.signs 0 box20987_0_gram1_right

private def box20987_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_0_gram1_right 0 0 0 7 (89512291284735) false).map Grid.toRows)
private def box20987_0_gram3_left : Option (Grid 12) := box20987_0_gram3_leftRows.map Grid.ofRows
private theorem box20987_0_gram3_left_eq : splitChild? row20987Orientation.signs box20987_0_gram1_right 0 0 0 7 (89512291284735) false = box20987_0_gram3_left := by decide +kernel

private def box20987_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_0_gram1_right 0 0 0 7 (89512291284735) true).map Grid.toRows)
private def box20987_0_gram3_right : Option (Grid 12) := box20987_0_gram3_rightRows.map Grid.ofRows
private theorem box20987_0_gram3_right_eq : splitChild? row20987Orientation.signs box20987_0_gram1_right 0 0 0 7 (89512291284735) true = box20987_0_gram3_right := by decide +kernel

private def box20987_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_0_gram3_left.bind (run row20987Orientation.signs 4 0x7531754071407130))).map Grid.toRows)
private def box20987_0_gram4_run0 : Option (Grid 12) := box20987_0_gram4_run0Rows.map Grid.ofRows
private theorem box20987_0_gram4_run0_eq : (box20987_0_gram3_left.bind (run row20987Orientation.signs 4 0x7531754071407130)) = box20987_0_gram4_run0 := by decide +kernel

private theorem box20987_0_gram4_run : box20987_0_gram3_left.bind (run row20987Orientation.signs 4 0x7531754071407130) = box20987_0_gram4_run0 :=
  box20987_0_gram4_run0_eq

def box20987_0_gram4 : Tree 12 := .close 4 0x7531754071407130
private theorem box20987_0_gram4_checked : box20987_0_gram4.checkToFrom row20987Orientation.signs (fun _ => false) box20987_0_gram3_left = true :=
  Tree.checkToFrom_close_eq box20987_0_gram4_run (by decide +kernel)

private def box20987_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_0_gram3_right.bind (run row20987Orientation.signs 5 0xb57371327364b2707640))).map Grid.toRows)
private def box20987_0_gram5_run0 : Option (Grid 12) := box20987_0_gram5_run0Rows.map Grid.ofRows
private theorem box20987_0_gram5_run0_eq : (box20987_0_gram3_right.bind (run row20987Orientation.signs 5 0xb57371327364b2707640)) = box20987_0_gram5_run0 := by decide +kernel

private theorem box20987_0_gram5_run : box20987_0_gram3_right.bind (run row20987Orientation.signs 5 0xb57371327364b2707640) = box20987_0_gram5_run0 :=
  box20987_0_gram5_run0_eq

private def box20987_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_0_gram5_run0 0 0 0 11 (24855403652754) false).map Grid.toRows)
private def box20987_0_gram5_left : Option (Grid 12) := box20987_0_gram5_leftRows.map Grid.ofRows
private theorem box20987_0_gram5_left_eq : splitChild? row20987Orientation.signs box20987_0_gram5_run0 0 0 0 11 (24855403652754) false = box20987_0_gram5_left := by decide +kernel

private def box20987_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_0_gram5_run0 0 0 0 11 (24855403652754) true).map Grid.toRows)
private def box20987_0_gram5_right : Option (Grid 12) := box20987_0_gram5_rightRows.map Grid.ofRows
private theorem box20987_0_gram5_right_eq : splitChild? row20987Orientation.signs box20987_0_gram5_run0 0 0 0 11 (24855403652754) true = box20987_0_gram5_right := by decide +kernel

private def box20987_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_0_gram5_left.bind (run row20987Orientation.signs 12 0x93b891759351b340b14075b991b5b470b540b430b130b120))).map Grid.toRows)
private def box20987_0_gram6_run0 : Option (Grid 12) := box20987_0_gram6_run0Rows.map Grid.ofRows
private theorem box20987_0_gram6_run0_eq : (box20987_0_gram5_left.bind (run row20987Orientation.signs 12 0x93b891759351b340b14075b991b5b470b540b430b130b120)) = box20987_0_gram6_run0 := by decide +kernel

private theorem box20987_0_gram6_run : box20987_0_gram5_left.bind (run row20987Orientation.signs 12 0x93b891759351b340b14075b991b5b470b540b430b130b120) = box20987_0_gram6_run0 :=
  box20987_0_gram6_run0_eq

private def box20987_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_0_gram6_run0 0 0 0 7 (112162944191957) false).map Grid.toRows)
private def box20987_0_gram6_left : Option (Grid 12) := box20987_0_gram6_leftRows.map Grid.ofRows
private theorem box20987_0_gram6_left_eq : splitChild? row20987Orientation.signs box20987_0_gram6_run0 0 0 0 7 (112162944191957) false = box20987_0_gram6_left := by decide +kernel

private def box20987_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_0_gram6_run0 0 0 0 7 (112162944191957) true).map Grid.toRows)
private def box20987_0_gram6_right : Option (Grid 12) := box20987_0_gram6_rightRows.map Grid.ofRows
private theorem box20987_0_gram6_right_eq : splitChild? row20987Orientation.signs box20987_0_gram6_run0 0 0 0 7 (112162944191957) true = box20987_0_gram6_right := by decide +kernel

private def box20987_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_0_gram6_left.bind (run row20987Orientation.signs 28 0xb49797b594b5b4959475975393415470b540541075b993b791b797b591b55074b5739753753294b154715371b470b3703270734071407130))).map Grid.toRows)
private def box20987_0_gram7_run0 : Option (Grid 12) := box20987_0_gram7_run0Rows.map Grid.ofRows
private theorem box20987_0_gram7_run0_eq : (box20987_0_gram6_left.bind (run row20987Orientation.signs 28 0xb49797b594b5b4959475975393415470b540541075b993b791b797b591b55074b5739753753294b154715371b470b3703270734071407130)) = box20987_0_gram7_run0 := by decide +kernel

private theorem box20987_0_gram7_run : box20987_0_gram6_left.bind (run row20987Orientation.signs 28 0xb49797b594b5b4959475975393415470b540541075b993b791b797b591b55074b5739753753294b154715371b470b3703270734071407130) = box20987_0_gram7_run0 :=
  box20987_0_gram7_run0_eq

def box20987_0_gram7 : Tree 12 := .close 28 0xb49797b594b5b4959475975393415470b540541075b993b791b797b591b55074b5739753753294b154715371b470b3703270734071407130
private theorem box20987_0_gram7_checked : box20987_0_gram7.checkToFrom row20987Orientation.signs (fun _ => false) box20987_0_gram6_left = true :=
  Tree.checkToFrom_close_eq box20987_0_gram7_run (by decide +kernel)

private def box20987_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_0_gram6_right.bind (run row20987Orientation.signs 14 0xb59797b5b5739753935175b993b891b5b573753232b0b370b2707340))).map Grid.toRows)
private def box20987_0_gram8_run0 : Option (Grid 12) := box20987_0_gram8_run0Rows.map Grid.ofRows
private theorem box20987_0_gram8_run0_eq : (box20987_0_gram6_right.bind (run row20987Orientation.signs 14 0xb59797b5b5739753935175b993b891b5b573753232b0b370b2707340)) = box20987_0_gram8_run0 := by decide +kernel

private theorem box20987_0_gram8_run : box20987_0_gram6_right.bind (run row20987Orientation.signs 14 0xb59797b5b5739753935175b993b891b5b573753232b0b370b2707340) = box20987_0_gram8_run0 :=
  box20987_0_gram8_run0_eq

def box20987_0_gram8 : Tree 12 := .close 14 0xb59797b5b5739753935175b993b891b5b573753232b0b370b2707340
private theorem box20987_0_gram8_checked : box20987_0_gram8.checkToFrom row20987Orientation.signs (fun _ => false) box20987_0_gram6_right = true :=
  Tree.checkToFrom_close_eq box20987_0_gram8_run (by decide +kernel)

def box20987_0_gram6 : Tree 12 := .split 12 0x93b891759351b340b14075b991b5b470b540b430b130b120 0 7 (112162944191957) box20987_0_gram7 box20987_0_gram8
private theorem box20987_0_gram6_checked : box20987_0_gram6.checkToFrom row20987Orientation.signs (fun _ => false) box20987_0_gram5_left = true :=
  Tree.checkToFrom_split_eq box20987_0_gram6_run box20987_0_gram6_left_eq box20987_0_gram6_right_eq box20987_0_gram7_checked box20987_0_gram8_checked

private def box20987_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_0_gram5_right.bind (run row20987Orientation.signs 1 0xb430))).map Grid.toRows)
private def box20987_0_gram9_run0 : Option (Grid 12) := box20987_0_gram9_run0Rows.map Grid.ofRows
private theorem box20987_0_gram9_run0_eq : (box20987_0_gram5_right.bind (run row20987Orientation.signs 1 0xb430)) = box20987_0_gram9_run0 := by decide +kernel

private theorem box20987_0_gram9_run : box20987_0_gram5_right.bind (run row20987Orientation.signs 1 0xb430) = box20987_0_gram9_run0 :=
  box20987_0_gram9_run0_eq

private def box20987_0_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_0_gram9_run0 0 0 0 7 (112162944191957) false).map Grid.toRows)
private def box20987_0_gram9_left : Option (Grid 12) := box20987_0_gram9_leftRows.map Grid.ofRows
private theorem box20987_0_gram9_left_eq : splitChild? row20987Orientation.signs box20987_0_gram9_run0 0 0 0 7 (112162944191957) false = box20987_0_gram9_left := by decide +kernel

private def box20987_0_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_0_gram9_run0 0 0 0 7 (112162944191957) true).map Grid.toRows)
private def box20987_0_gram9_right : Option (Grid 12) := box20987_0_gram9_rightRows.map Grid.ofRows
private theorem box20987_0_gram9_right_eq : splitChild? row20987Orientation.signs box20987_0_gram9_run0 0 0 0 7 (112162944191957) true = box20987_0_gram9_right := by decide +kernel

private def box20987_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_0_gram9_left.bind (run row20987Orientation.signs 32 0x53b993b8937593b497b194b198715371b14097b591b5b47591757354715487b3b5735470b5407540b340b140b1305471537150717541b470b370734071407130))).map Grid.toRows)
private def box20987_0_gram10_run0 : Option (Grid 12) := box20987_0_gram10_run0Rows.map Grid.ofRows
private theorem box20987_0_gram10_run0_eq : (box20987_0_gram9_left.bind (run row20987Orientation.signs 32 0x53b993b8937593b497b194b198715371b14097b591b5b47591757354715487b3b5735470b5407540b340b140b1305471537150717541b470b370734071407130)) = box20987_0_gram10_run0 := by decide +kernel

private theorem box20987_0_gram10_run : box20987_0_gram9_left.bind (run row20987Orientation.signs 32 0x53b993b8937593b497b194b198715371b14097b591b5b47591757354715487b3b5735470b5407540b340b140b1305471537150717541b470b370734071407130) = box20987_0_gram10_run0 :=
  box20987_0_gram10_run0_eq

def box20987_0_gram10 : Tree 12 := .close 32 0x53b993b8937593b497b194b198715371b14097b591b5b47591757354715487b3b5735470b5407540b340b140b1305471537150717541b470b370734071407130
private theorem box20987_0_gram10_checked : box20987_0_gram10.checkToFrom row20987Orientation.signs (fun _ => false) box20987_0_gram9_left = true :=
  Tree.checkToFrom_close_eq box20987_0_gram10_run (by decide +kernel)

private def box20987_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_0_gram9_right.bind (run row20987Orientation.signs 9 0x736476406340713093b86072b37076407340))).map Grid.toRows)
private def box20987_0_gram11_run0 : Option (Grid 12) := box20987_0_gram11_run0Rows.map Grid.ofRows
private theorem box20987_0_gram11_run0_eq : (box20987_0_gram9_right.bind (run row20987Orientation.signs 9 0x736476406340713093b86072b37076407340)) = box20987_0_gram11_run0 := by decide +kernel

private theorem box20987_0_gram11_run : box20987_0_gram9_right.bind (run row20987Orientation.signs 9 0x736476406340713093b86072b37076407340) = box20987_0_gram11_run0 :=
  box20987_0_gram11_run0_eq

private def box20987_0_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_0_gram11_run0 0 0 0 11 (42785341630194) false).map Grid.toRows)
private def box20987_0_gram11_left : Option (Grid 12) := box20987_0_gram11_leftRows.map Grid.ofRows
private theorem box20987_0_gram11_left_eq : splitChild? row20987Orientation.signs box20987_0_gram11_run0 0 0 0 11 (42785341630194) false = box20987_0_gram11_left := by decide +kernel

private def box20987_0_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_0_gram11_run0 0 0 0 11 (42785341630194) true).map Grid.toRows)
private def box20987_0_gram11_right : Option (Grid 12) := box20987_0_gram11_rightRows.map Grid.ofRows
private theorem box20987_0_gram11_right_eq : splitChild? row20987Orientation.signs box20987_0_gram11_run0 0 0 0 11 (42785341630194) true = box20987_0_gram11_right := by decide +kernel

private def box20987_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_0_gram11_left.bind (run row20987Orientation.signs 19 0x91b791b59753b532753297b193517140b13093b891b59175b273b532703232b0b370b270b130))).map Grid.toRows)
private def box20987_0_gram12_run0 : Option (Grid 12) := box20987_0_gram12_run0Rows.map Grid.ofRows
private theorem box20987_0_gram12_run0_eq : (box20987_0_gram11_left.bind (run row20987Orientation.signs 19 0x91b791b59753b532753297b193517140b13093b891b59175b273b532703232b0b370b270b130)) = box20987_0_gram12_run0 := by decide +kernel

private theorem box20987_0_gram12_run : box20987_0_gram11_left.bind (run row20987Orientation.signs 19 0x91b791b59753b532753297b193517140b13093b891b59175b273b532703232b0b370b270b130) = box20987_0_gram12_run0 :=
  box20987_0_gram12_run0_eq

def box20987_0_gram12 : Tree 12 := .close 19 0x91b791b59753b532753297b193517140b13093b891b59175b273b532703232b0b370b270b130
private theorem box20987_0_gram12_checked : box20987_0_gram12.checkToFrom row20987Orientation.signs (fun _ => false) box20987_0_gram11_left = true :=
  Tree.checkToFrom_close_eq box20987_0_gram12_run (by decide +kernel)

private def box20987_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_0_gram11_right.bind (run row20987Orientation.signs 17 0x54b994b79753b53294b154719351b470b270714091b5b5327532703232b0b270b130))).map Grid.toRows)
private def box20987_0_gram13_run0 : Option (Grid 12) := box20987_0_gram13_run0Rows.map Grid.ofRows
private theorem box20987_0_gram13_run0_eq : (box20987_0_gram11_right.bind (run row20987Orientation.signs 17 0x54b994b79753b53294b154719351b470b270714091b5b5327532703232b0b270b130)) = box20987_0_gram13_run0 := by decide +kernel

private theorem box20987_0_gram13_run : box20987_0_gram11_right.bind (run row20987Orientation.signs 17 0x54b994b79753b53294b154719351b470b270714091b5b5327532703232b0b270b130) = box20987_0_gram13_run0 :=
  box20987_0_gram13_run0_eq

def box20987_0_gram13 : Tree 12 := .close 17 0x54b994b79753b53294b154719351b470b270714091b5b5327532703232b0b270b130
private theorem box20987_0_gram13_checked : box20987_0_gram13.checkToFrom row20987Orientation.signs (fun _ => false) box20987_0_gram11_right = true :=
  Tree.checkToFrom_close_eq box20987_0_gram13_run (by decide +kernel)

def box20987_0_gram11 : Tree 12 := .split 9 0x736476406340713093b86072b37076407340 0 11 (42785341630194) box20987_0_gram12 box20987_0_gram13
private theorem box20987_0_gram11_checked : box20987_0_gram11.checkToFrom row20987Orientation.signs (fun _ => false) box20987_0_gram9_right = true :=
  Tree.checkToFrom_split_eq box20987_0_gram11_run box20987_0_gram11_left_eq box20987_0_gram11_right_eq box20987_0_gram12_checked box20987_0_gram13_checked

def box20987_0_gram9 : Tree 12 := .split 1 0xb430 0 7 (112162944191957) box20987_0_gram10 box20987_0_gram11
private theorem box20987_0_gram9_checked : box20987_0_gram9.checkToFrom row20987Orientation.signs (fun _ => false) box20987_0_gram5_right = true :=
  Tree.checkToFrom_split_eq box20987_0_gram9_run box20987_0_gram9_left_eq box20987_0_gram9_right_eq box20987_0_gram10_checked box20987_0_gram11_checked

def box20987_0_gram5 : Tree 12 := .split 5 0xb57371327364b2707640 0 11 (24855403652754) box20987_0_gram6 box20987_0_gram9
private theorem box20987_0_gram5_checked : box20987_0_gram5.checkToFrom row20987Orientation.signs (fun _ => false) box20987_0_gram3_right = true :=
  Tree.checkToFrom_split_eq box20987_0_gram5_run box20987_0_gram5_left_eq box20987_0_gram5_right_eq box20987_0_gram6_checked box20987_0_gram9_checked

def box20987_0_gram3 : Tree 12 := .split 0 0x0 0 7 (89512291284735) box20987_0_gram4 box20987_0_gram5
private theorem box20987_0_gram3_checked : box20987_0_gram3.checkToFrom row20987Orientation.signs (fun _ => false) box20987_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box20987_0_gram3_run box20987_0_gram3_left_eq box20987_0_gram3_right_eq box20987_0_gram4_checked box20987_0_gram5_checked

def box20987_0_gram1 : Tree 12 := .split 18 0x5410b0737032502121303210705421532130541032102153502121303210215321303210 0 11 (-11004472302125) box20987_0_gram2 box20987_0_gram3
theorem box20987_0_gram1_checked : box20987_0_gram1.checkToFrom row20987Orientation.signs (fun _ => false) box20987_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box20987_0_gram1_run box20987_0_gram1_left_eq box20987_0_gram1_right_eq box20987_0_gram2_checked box20987_0_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
