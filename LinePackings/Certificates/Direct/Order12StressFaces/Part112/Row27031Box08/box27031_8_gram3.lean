module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27031Box08.Bounds

/-! # Gram checks for row 27031 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27031_8_gram3_run : box27031_8_gram2_left.bind (run row27031Orientation.signs 0 0x0) = box27031_8_gram2_left :=
  run_from_zero row27031Orientation.signs 0 box27031_8_gram2_left

private def box27031_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram2_left 0 0 4 7 (-114671920349500) false).map Grid.toRows)
private def box27031_8_gram3_left : Option (Grid 12) := box27031_8_gram3_leftRows.map Grid.ofRows
private theorem box27031_8_gram3_left_eq : splitChild? row27031Orientation.signs box27031_8_gram2_left 0 0 4 7 (-114671920349500) false = box27031_8_gram3_left := by decide +kernel

private def box27031_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram2_left 0 0 4 7 (-114671920349500) true).map Grid.toRows)
private def box27031_8_gram3_right : Option (Grid 12) := box27031_8_gram3_rightRows.map Grid.ofRows
private theorem box27031_8_gram3_right_eq : splitChild? row27031Orientation.signs box27031_8_gram2_left 0 0 4 7 (-114671920349500) true = box27031_8_gram3_right := by decide +kernel

private theorem box27031_8_gram4_run : box27031_8_gram3_left.bind (run row27031Orientation.signs 0 0x0) = box27031_8_gram3_left :=
  run_from_zero row27031Orientation.signs 0 box27031_8_gram3_left

private def box27031_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram3_left 0 0 0 10 (-160014801029819) false).map Grid.toRows)
private def box27031_8_gram4_left : Option (Grid 12) := box27031_8_gram4_leftRows.map Grid.ofRows
private theorem box27031_8_gram4_left_eq : splitChild? row27031Orientation.signs box27031_8_gram3_left 0 0 0 10 (-160014801029819) false = box27031_8_gram4_left := by decide +kernel

private def box27031_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram3_left 0 0 0 10 (-160014801029819) true).map Grid.toRows)
private def box27031_8_gram4_right : Option (Grid 12) := box27031_8_gram4_rightRows.map Grid.ofRows
private theorem box27031_8_gram4_right_eq : splitChild? row27031Orientation.signs box27031_8_gram3_left 0 0 0 10 (-160014801029819) true = box27031_8_gram4_right := by decide +kernel

private def box27031_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram4_left.bind (run row27031Orientation.signs 10 0x425175a0a2305410521050a1a341a130a320a410))).map Grid.toRows)
private def box27031_8_gram5_run0 : Option (Grid 12) := box27031_8_gram5_run0Rows.map Grid.ofRows
private theorem box27031_8_gram5_run0_eq : (box27031_8_gram4_left.bind (run row27031Orientation.signs 10 0x425175a0a2305410521050a1a341a130a320a410)) = box27031_8_gram5_run0 := by decide +kernel

private theorem box27031_8_gram5_run : box27031_8_gram4_left.bind (run row27031Orientation.signs 10 0x425175a0a2305410521050a1a341a130a320a410) = box27031_8_gram5_run0 :=
  box27031_8_gram5_run0_eq

private def box27031_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram5_run0 0 0 0 7 (68451477373796) false).map Grid.toRows)
private def box27031_8_gram5_left : Option (Grid 12) := box27031_8_gram5_leftRows.map Grid.ofRows
private theorem box27031_8_gram5_left_eq : splitChild? row27031Orientation.signs box27031_8_gram5_run0 0 0 0 7 (68451477373796) false = box27031_8_gram5_left := by decide +kernel

private def box27031_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram5_run0 0 0 0 7 (68451477373796) true).map Grid.toRows)
private def box27031_8_gram5_right : Option (Grid 12) := box27031_8_gram5_rightRows.map Grid.ofRows
private theorem box27031_8_gram5_right_eq : splitChild? row27031Orientation.signs box27031_8_gram5_run0 0 0 0 7 (68451477373796) true = box27031_8_gram5_right := by decide +kernel

private def box27031_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram5_left.bind (run row27031Orientation.signs 8 0x543153212130325052a775a071a0a270))).map Grid.toRows)
private def box27031_8_gram6_run0 : Option (Grid 12) := box27031_8_gram6_run0Rows.map Grid.ofRows
private theorem box27031_8_gram6_run0_eq : (box27031_8_gram5_left.bind (run row27031Orientation.signs 8 0x543153212130325052a775a071a0a270)) = box27031_8_gram6_run0 := by decide +kernel

private theorem box27031_8_gram6_run : box27031_8_gram5_left.bind (run row27031Orientation.signs 8 0x543153212130325052a775a071a0a270) = box27031_8_gram6_run0 :=
  box27031_8_gram6_run0_eq

private def box27031_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram6_run0 0 0 4 7 (-160892363325204) false).map Grid.toRows)
private def box27031_8_gram6_left : Option (Grid 12) := box27031_8_gram6_leftRows.map Grid.ofRows
private theorem box27031_8_gram6_left_eq : splitChild? row27031Orientation.signs box27031_8_gram6_run0 0 0 4 7 (-160892363325204) false = box27031_8_gram6_left := by decide +kernel

private def box27031_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram6_run0 0 0 4 7 (-160892363325204) true).map Grid.toRows)
private def box27031_8_gram6_right : Option (Grid 12) := box27031_8_gram6_rightRows.map Grid.ofRows
private theorem box27031_8_gram6_right_eq : splitChild? row27031Orientation.signs box27031_8_gram6_run0 0 0 4 7 (-160892363325204) true = box27031_8_gram6_right := by decide +kernel

private def box27031_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram6_left.bind (run row27031Orientation.signs 17 0x71537143735273427142423153217540213073205410321050212140214342a74231))).map Grid.toRows)
private def box27031_8_gram7_run0 : Option (Grid 12) := box27031_8_gram7_run0Rows.map Grid.ofRows
private theorem box27031_8_gram7_run0_eq : (box27031_8_gram6_left.bind (run row27031Orientation.signs 17 0x71537143735273427142423153217540213073205410321050212140214342a74231)) = box27031_8_gram7_run0 := by decide +kernel

private theorem box27031_8_gram7_run : box27031_8_gram6_left.bind (run row27031Orientation.signs 17 0x71537143735273427142423153217540213073205410321050212140214342a74231) = box27031_8_gram7_run0 :=
  box27031_8_gram7_run0_eq

def box27031_8_gram7 : Tree 12 := .close 17 0x71537143735273427142423153217540213073205410321050212140214342a74231
private theorem box27031_8_gram7_checked : box27031_8_gram7.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram6_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram7_run (by decide +kernel)

private def box27031_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram6_right.bind (run row27031Orientation.signs 12 0x742042a7a2537043a3527341534142315470754071407320))).map Grid.toRows)
private def box27031_8_gram8_run0 : Option (Grid 12) := box27031_8_gram8_run0Rows.map Grid.ofRows
private theorem box27031_8_gram8_run0_eq : (box27031_8_gram6_right.bind (run row27031Orientation.signs 12 0x742042a7a2537043a3527341534142315470754071407320)) = box27031_8_gram8_run0 := by decide +kernel

private theorem box27031_8_gram8_run : box27031_8_gram6_right.bind (run row27031Orientation.signs 12 0x742042a7a2537043a3527341534142315470754071407320) = box27031_8_gram8_run0 :=
  box27031_8_gram8_run0_eq

def box27031_8_gram8 : Tree 12 := .close 12 0x742042a7a2537043a3527341534142315470754071407320
private theorem box27031_8_gram8_checked : box27031_8_gram8.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram6_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram8_run (by decide +kernel)

def box27031_8_gram6 : Tree 12 := .split 8 0x543153212130325052a775a071a0a270 4 7 (-160892363325204) box27031_8_gram7 box27031_8_gram8
private theorem box27031_8_gram6_checked : box27031_8_gram6.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram5_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram6_run box27031_8_gram6_left_eq box27031_8_gram6_right_eq box27031_8_gram7_checked box27031_8_gram8_checked

private theorem box27031_8_gram9_run : box27031_8_gram5_right.bind (run row27031Orientation.signs 0 0x0) = box27031_8_gram5_right :=
  run_from_zero row27031Orientation.signs 0 box27031_8_gram5_right

private def box27031_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram5_right 0 0 4 7 (-160892363325204) false).map Grid.toRows)
private def box27031_8_gram9_left : Option (Grid 12) := box27031_8_gram9_leftRows.map Grid.ofRows
private theorem box27031_8_gram9_left_eq : splitChild? row27031Orientation.signs box27031_8_gram5_right 0 0 4 7 (-160892363325204) false = box27031_8_gram9_left := by decide +kernel

private def box27031_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram5_right 0 0 4 7 (-160892363325204) true).map Grid.toRows)
private def box27031_8_gram9_right : Option (Grid 12) := box27031_8_gram9_rightRows.map Grid.ofRows
private theorem box27031_8_gram9_right_eq : splitChild? row27031Orientation.signs box27031_8_gram5_right 0 0 4 7 (-160892363325204) true = box27031_8_gram9_right := by decide +kernel

private def box27031_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram9_left.bind (run row27031Orientation.signs 10 0x3250521021303250521021303250521021303250))).map Grid.toRows)
private def box27031_8_gram10_run0 : Option (Grid 12) := box27031_8_gram10_run0Rows.map Grid.ofRows
private theorem box27031_8_gram10_run0_eq : (box27031_8_gram9_left.bind (run row27031Orientation.signs 10 0x3250521021303250521021303250521021303250)) = box27031_8_gram10_run0 := by decide +kernel

private theorem box27031_8_gram10_run : box27031_8_gram9_left.bind (run row27031Orientation.signs 10 0x3250521021303250521021303250521021303250) = box27031_8_gram10_run0 :=
  box27031_8_gram10_run0_eq

private def box27031_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram10_run0 0 0 0 10 (-183563803665364) false).map Grid.toRows)
private def box27031_8_gram10_left : Option (Grid 12) := box27031_8_gram10_leftRows.map Grid.ofRows
private theorem box27031_8_gram10_left_eq : splitChild? row27031Orientation.signs box27031_8_gram10_run0 0 0 0 10 (-183563803665364) false = box27031_8_gram10_left := by decide +kernel

private def box27031_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram10_run0 0 0 0 10 (-183563803665364) true).map Grid.toRows)
private def box27031_8_gram10_right : Option (Grid 12) := box27031_8_gram10_rightRows.map Grid.ofRows
private theorem box27031_8_gram10_right_eq : splitChild? row27031Orientation.signs box27031_8_gram10_run0 0 0 0 10 (-183563803665364) true = box27031_8_gram10_right := by decide +kernel

private def box27031_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram10_left.bind (run row27031Orientation.signs 1 0xa210))).map Grid.toRows)
private def box27031_8_gram11_run0 : Option (Grid 12) := box27031_8_gram11_run0Rows.map Grid.ofRows
private theorem box27031_8_gram11_run0_eq : (box27031_8_gram10_left.bind (run row27031Orientation.signs 1 0xa210)) = box27031_8_gram11_run0 := by decide +kernel

private theorem box27031_8_gram11_run : box27031_8_gram10_left.bind (run row27031Orientation.signs 1 0xa210) = box27031_8_gram11_run0 :=
  box27031_8_gram11_run0_eq

def box27031_8_gram11 : Tree 12 := .close 1 0xa210
private theorem box27031_8_gram11_checked : box27031_8_gram11.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram10_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram11_run (by decide +kernel)

private def box27031_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram10_right.bind (run row27031Orientation.signs 32 0x214042102143324021304210214332402130423132402130214342313240213042313240213042313240213042313240423132505210213032502150521042a750a1a431a230a1302130a410a310))).map Grid.toRows)
private def box27031_8_gram12_run0 : Option (Grid 12) := box27031_8_gram12_run0Rows.map Grid.ofRows
private theorem box27031_8_gram12_run0_eq : (box27031_8_gram10_right.bind (run row27031Orientation.signs 32 0x214042102143324021304210214332402130423132402130214342313240213042313240213042313240213042313240423132505210213032502150521042a750a1a431a230a1302130a410a310)) = box27031_8_gram12_run0 := by decide +kernel

private def box27031_8_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram12_run0.bind (run row27031Orientation.signs 7 0x2140421021433240213042102143))).map Grid.toRows)
private def box27031_8_gram12_run32 : Option (Grid 12) := box27031_8_gram12_run32Rows.map Grid.ofRows
private theorem box27031_8_gram12_run32_eq : (box27031_8_gram12_run0.bind (run row27031Orientation.signs 7 0x2140421021433240213042102143)) = box27031_8_gram12_run32 := by decide +kernel

private theorem box27031_8_gram12_run : box27031_8_gram10_right.bind (run row27031Orientation.signs 39 0x214042102143324021304210214332402130423132402130214342313240213042313240213042313240213042313240423132505210213032502150521042a750a1a431a230a1302130a410a310) = box27031_8_gram12_run32 :=
  run_from_eq row27031Orientation.signs 32 7 0x214042102143324021304210214332402130423132402130214342313240213042313240213042313240213042313240423132505210213032502150521042a750a1a431a230a1302130a410a310 box27031_8_gram12_run0_eq (box27031_8_gram12_run32_eq)

private def box27031_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram12_run32 0 0 0 7 (91561698861648) false).map Grid.toRows)
private def box27031_8_gram12_left : Option (Grid 12) := box27031_8_gram12_leftRows.map Grid.ofRows
private theorem box27031_8_gram12_left_eq : splitChild? row27031Orientation.signs box27031_8_gram12_run32 0 0 0 7 (91561698861648) false = box27031_8_gram12_left := by decide +kernel

private def box27031_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram12_run32 0 0 0 7 (91561698861648) true).map Grid.toRows)
private def box27031_8_gram12_right : Option (Grid 12) := box27031_8_gram12_rightRows.map Grid.ofRows
private theorem box27031_8_gram12_right_eq : splitChild? row27031Orientation.signs box27031_8_gram12_run32 0 0 0 7 (91561698861648) true = box27031_8_gram12_right := by decide +kernel

private def box27031_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram12_left.bind (run row27031Orientation.signs 6 0x742142707140742071204210))).map Grid.toRows)
private def box27031_8_gram13_run0 : Option (Grid 12) := box27031_8_gram13_run0Rows.map Grid.ofRows
private theorem box27031_8_gram13_run0_eq : (box27031_8_gram12_left.bind (run row27031Orientation.signs 6 0x742142707140742071204210)) = box27031_8_gram13_run0 := by decide +kernel

private theorem box27031_8_gram13_run : box27031_8_gram12_left.bind (run row27031Orientation.signs 6 0x742142707140742071204210) = box27031_8_gram13_run0 :=
  box27031_8_gram13_run0_eq

def box27031_8_gram13 : Tree 12 := .close 6 0x742142707140742071204210
private theorem box27031_8_gram13_checked : box27031_8_gram13.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram12_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram13_run (by decide +kernel)

private def box27031_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram12_right.bind (run row27031Orientation.signs 14 0x429792a4a974a273a4727342a4717341423121307420712042103210))).map Grid.toRows)
private def box27031_8_gram14_run0 : Option (Grid 12) := box27031_8_gram14_run0Rows.map Grid.ofRows
private theorem box27031_8_gram14_run0_eq : (box27031_8_gram12_right.bind (run row27031Orientation.signs 14 0x429792a4a974a273a4727342a4717341423121307420712042103210)) = box27031_8_gram14_run0 := by decide +kernel

private theorem box27031_8_gram14_run : box27031_8_gram12_right.bind (run row27031Orientation.signs 14 0x429792a4a974a273a4727342a4717341423121307420712042103210) = box27031_8_gram14_run0 :=
  box27031_8_gram14_run0_eq

def box27031_8_gram14 : Tree 12 := .close 14 0x429792a4a974a273a4727342a4717341423121307420712042103210
private theorem box27031_8_gram14_checked : box27031_8_gram14.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram12_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram14_run (by decide +kernel)

def box27031_8_gram12 : Tree 12 := .split 39 0x214042102143324021304210214332402130423132402130214342313240213042313240213042313240213042313240423132505210213032502150521042a750a1a431a230a1302130a410a310 0 7 (91561698861648) box27031_8_gram13 box27031_8_gram14
private theorem box27031_8_gram12_checked : box27031_8_gram12.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram10_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram12_run box27031_8_gram12_left_eq box27031_8_gram12_right_eq box27031_8_gram13_checked box27031_8_gram14_checked

def box27031_8_gram10 : Tree 12 := .split 10 0x3250521021303250521021303250521021303250 0 10 (-183563803665364) box27031_8_gram11 box27031_8_gram12
private theorem box27031_8_gram10_checked : box27031_8_gram10.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram9_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram10_run box27031_8_gram10_left_eq box27031_8_gram10_right_eq box27031_8_gram11_checked box27031_8_gram12_checked

private def box27031_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram9_right.bind (run row27031Orientation.signs 10 0x742042107042423121302143325052a742a77540))).map Grid.toRows)
private def box27031_8_gram15_run0 : Option (Grid 12) := box27031_8_gram15_run0Rows.map Grid.ofRows
private theorem box27031_8_gram15_run0_eq : (box27031_8_gram9_right.bind (run row27031Orientation.signs 10 0x742042107042423121302143325052a742a77540)) = box27031_8_gram15_run0 := by decide +kernel

private theorem box27031_8_gram15_run : box27031_8_gram9_right.bind (run row27031Orientation.signs 10 0x742042107042423121302143325052a742a77540) = box27031_8_gram15_run0 :=
  box27031_8_gram15_run0_eq

def box27031_8_gram15 : Tree 12 := .close 10 0x742042107042423121302143325052a742a77540
private theorem box27031_8_gram15_checked : box27031_8_gram15.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram9_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram15_run (by decide +kernel)

def box27031_8_gram9 : Tree 12 := .split 0 0x0 4 7 (-160892363325204) box27031_8_gram10 box27031_8_gram15
private theorem box27031_8_gram9_checked : box27031_8_gram9.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram5_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram9_run box27031_8_gram9_left_eq box27031_8_gram9_right_eq box27031_8_gram10_checked box27031_8_gram15_checked

def box27031_8_gram5 : Tree 12 := .split 10 0x425175a0a2305410521050a1a341a130a320a410 0 7 (68451477373796) box27031_8_gram6 box27031_8_gram9
private theorem box27031_8_gram5_checked : box27031_8_gram5.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram4_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram5_run box27031_8_gram5_left_eq box27031_8_gram5_right_eq box27031_8_gram6_checked box27031_8_gram9_checked

private theorem box27031_8_gram16_run : box27031_8_gram4_right.bind (run row27031Orientation.signs 0 0x0) = box27031_8_gram4_right :=
  run_from_zero row27031Orientation.signs 0 box27031_8_gram4_right

private def box27031_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram4_right 0 0 0 7 (68451477373796) false).map Grid.toRows)
private def box27031_8_gram16_left : Option (Grid 12) := box27031_8_gram16_leftRows.map Grid.ofRows
private theorem box27031_8_gram16_left_eq : splitChild? row27031Orientation.signs box27031_8_gram4_right 0 0 0 7 (68451477373796) false = box27031_8_gram16_left := by decide +kernel

private def box27031_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram4_right 0 0 0 7 (68451477373796) true).map Grid.toRows)
private def box27031_8_gram16_right : Option (Grid 12) := box27031_8_gram16_rightRows.map Grid.ofRows
private theorem box27031_8_gram16_right_eq : splitChild? row27031Orientation.signs box27031_8_gram4_right 0 0 0 7 (68451477373796) true = box27031_8_gram16_right := by decide +kernel

private theorem box27031_8_gram17_run : box27031_8_gram16_left.bind (run row27031Orientation.signs 0 0x0) = box27031_8_gram16_left :=
  run_from_zero row27031Orientation.signs 0 box27031_8_gram16_left

private def box27031_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram16_left 0 0 4 7 (-160892363325204) false).map Grid.toRows)
private def box27031_8_gram17_left : Option (Grid 12) := box27031_8_gram17_leftRows.map Grid.ofRows
private theorem box27031_8_gram17_left_eq : splitChild? row27031Orientation.signs box27031_8_gram16_left 0 0 4 7 (-160892363325204) false = box27031_8_gram17_left := by decide +kernel

private def box27031_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram16_left 0 0 4 7 (-160892363325204) true).map Grid.toRows)
private def box27031_8_gram17_right : Option (Grid 12) := box27031_8_gram17_rightRows.map Grid.ofRows
private theorem box27031_8_gram17_right_eq : splitChild? row27031Orientation.signs box27031_8_gram16_left 0 0 4 7 (-160892363325204) true = box27031_8_gram17_right := by decide +kernel

private def box27031_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram17_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_8_gram18_run0 : Option (Grid 12) := box27031_8_gram18_run0Rows.map Grid.ofRows
private theorem box27031_8_gram18_run0_eq : (box27031_8_gram17_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_8_gram18_run0 := by decide +kernel

private theorem box27031_8_gram18_run : box27031_8_gram17_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_8_gram18_run0 :=
  box27031_8_gram18_run0_eq

private def box27031_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram18_run0 0 0 0 10 (-136465798394274) false).map Grid.toRows)
private def box27031_8_gram18_left : Option (Grid 12) := box27031_8_gram18_leftRows.map Grid.ofRows
private theorem box27031_8_gram18_left_eq : splitChild? row27031Orientation.signs box27031_8_gram18_run0 0 0 0 10 (-136465798394274) false = box27031_8_gram18_left := by decide +kernel

private def box27031_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram18_run0 0 0 0 10 (-136465798394274) true).map Grid.toRows)
private def box27031_8_gram18_right : Option (Grid 12) := box27031_8_gram18_rightRows.map Grid.ofRows
private theorem box27031_8_gram18_right_eq : splitChild? row27031Orientation.signs box27031_8_gram18_run0 0 0 0 10 (-136465798394274) true = box27031_8_gram18_right := by decide +kernel

private def box27031_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram18_left.bind (run row27031Orientation.signs 1 0xa130))).map Grid.toRows)
private def box27031_8_gram19_run0 : Option (Grid 12) := box27031_8_gram19_run0Rows.map Grid.ofRows
private theorem box27031_8_gram19_run0_eq : (box27031_8_gram18_left.bind (run row27031Orientation.signs 1 0xa130)) = box27031_8_gram19_run0 := by decide +kernel

private theorem box27031_8_gram19_run : box27031_8_gram18_left.bind (run row27031Orientation.signs 1 0xa130) = box27031_8_gram19_run0 :=
  box27031_8_gram19_run0_eq

private def box27031_8_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram19_run0 0 0 0 7 (45341255885944) false).map Grid.toRows)
private def box27031_8_gram19_left : Option (Grid 12) := box27031_8_gram19_leftRows.map Grid.ofRows
private theorem box27031_8_gram19_left_eq : splitChild? row27031Orientation.signs box27031_8_gram19_run0 0 0 0 7 (45341255885944) false = box27031_8_gram19_left := by decide +kernel

private def box27031_8_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram19_run0 0 0 0 7 (45341255885944) true).map Grid.toRows)
private def box27031_8_gram19_right : Option (Grid 12) := box27031_8_gram19_rightRows.map Grid.ofRows
private theorem box27031_8_gram19_right_eq : splitChild? row27031Orientation.signs box27031_8_gram19_run0 0 0 0 7 (45341255885944) true = box27031_8_gram19_right := by decide +kernel

private def box27031_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram19_left.bind (run row27031Orientation.signs 11 0x20a550727540541050a775407520541050a775a0a270))).map Grid.toRows)
private def box27031_8_gram20_run0 : Option (Grid 12) := box27031_8_gram20_run0Rows.map Grid.ofRows
private theorem box27031_8_gram20_run0_eq : (box27031_8_gram19_left.bind (run row27031Orientation.signs 11 0x20a550727540541050a775407520541050a775a0a270)) = box27031_8_gram20_run0 := by decide +kernel

private theorem box27031_8_gram20_run : box27031_8_gram19_left.bind (run row27031Orientation.signs 11 0x20a550727540541050a775407520541050a775a0a270) = box27031_8_gram20_run0 :=
  box27031_8_gram20_run0_eq

def box27031_8_gram20 : Tree 12 := .close 11 0x20a550727540541050a775407520541050a775a0a270
private theorem box27031_8_gram20_checked : box27031_8_gram20.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram19_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram20_run (by decide +kernel)

private theorem box27031_8_gram21_run : box27031_8_gram19_right.bind (run row27031Orientation.signs 0 0x0) = box27031_8_gram19_right :=
  run_from_zero row27031Orientation.signs 0 box27031_8_gram19_right

private def box27031_8_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram19_right 0 0 4 7 (-184002584813056) false).map Grid.toRows)
private def box27031_8_gram21_left : Option (Grid 12) := box27031_8_gram21_leftRows.map Grid.ofRows
private theorem box27031_8_gram21_left_eq : splitChild? row27031Orientation.signs box27031_8_gram19_right 0 0 4 7 (-184002584813056) false = box27031_8_gram21_left := by decide +kernel

private def box27031_8_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram19_right 0 0 4 7 (-184002584813056) true).map Grid.toRows)
private def box27031_8_gram21_right : Option (Grid 12) := box27031_8_gram21_rightRows.map Grid.ofRows
private theorem box27031_8_gram21_right_eq : splitChild? row27031Orientation.signs box27031_8_gram19_right 0 0 4 7 (-184002584813056) true = box27031_8_gram21_right := by decide +kernel

private def box27031_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram21_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194))).map Grid.toRows)
private def box27031_8_gram22_run0 : Option (Grid 12) := box27031_8_gram22_run0Rows.map Grid.ofRows
private theorem box27031_8_gram22_run0_eq : (box27031_8_gram21_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194)) = box27031_8_gram22_run0 := by decide +kernel

private theorem box27031_8_gram22_run : box27031_8_gram21_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194) = box27031_8_gram22_run0 :=
  box27031_8_gram22_run0_eq

def box27031_8_gram22 : Tree 12 := .close 5 0xa471a4707140a4977194
private theorem box27031_8_gram22_checked : box27031_8_gram22.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram21_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram22_run (by decide +kernel)

private def box27031_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram21_right.bind (run row27031Orientation.signs 3 0xa471a4707140))).map Grid.toRows)
private def box27031_8_gram23_run0 : Option (Grid 12) := box27031_8_gram23_run0Rows.map Grid.ofRows
private theorem box27031_8_gram23_run0_eq : (box27031_8_gram21_right.bind (run row27031Orientation.signs 3 0xa471a4707140)) = box27031_8_gram23_run0 := by decide +kernel

private theorem box27031_8_gram23_run : box27031_8_gram21_right.bind (run row27031Orientation.signs 3 0xa471a4707140) = box27031_8_gram23_run0 :=
  box27031_8_gram23_run0_eq

def box27031_8_gram23 : Tree 12 := .close 3 0xa471a4707140
private theorem box27031_8_gram23_checked : box27031_8_gram23.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram21_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram23_run (by decide +kernel)

def box27031_8_gram21 : Tree 12 := .split 0 0x0 4 7 (-184002584813056) box27031_8_gram22 box27031_8_gram23
private theorem box27031_8_gram21_checked : box27031_8_gram21.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram19_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram21_run box27031_8_gram21_left_eq box27031_8_gram21_right_eq box27031_8_gram22_checked box27031_8_gram23_checked

def box27031_8_gram19 : Tree 12 := .split 1 0xa130 0 7 (45341255885944) box27031_8_gram20 box27031_8_gram21
private theorem box27031_8_gram19_checked : box27031_8_gram19.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram18_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram19_run box27031_8_gram19_left_eq box27031_8_gram19_right_eq box27031_8_gram20_checked box27031_8_gram21_checked

private def box27031_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram18_right.bind (run row27031Orientation.signs 1 0xa130))).map Grid.toRows)
private def box27031_8_gram24_run0 : Option (Grid 12) := box27031_8_gram24_run0Rows.map Grid.ofRows
private theorem box27031_8_gram24_run0_eq : (box27031_8_gram18_right.bind (run row27031Orientation.signs 1 0xa130)) = box27031_8_gram24_run0 := by decide +kernel

private theorem box27031_8_gram24_run : box27031_8_gram18_right.bind (run row27031Orientation.signs 1 0xa130) = box27031_8_gram24_run0 :=
  box27031_8_gram24_run0_eq

private def box27031_8_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram24_run0 0 0 0 7 (45341255885944) false).map Grid.toRows)
private def box27031_8_gram24_left : Option (Grid 12) := box27031_8_gram24_leftRows.map Grid.ofRows
private theorem box27031_8_gram24_left_eq : splitChild? row27031Orientation.signs box27031_8_gram24_run0 0 0 0 7 (45341255885944) false = box27031_8_gram24_left := by decide +kernel

private def box27031_8_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram24_run0 0 0 0 7 (45341255885944) true).map Grid.toRows)
private def box27031_8_gram24_right : Option (Grid 12) := box27031_8_gram24_rightRows.map Grid.ofRows
private theorem box27031_8_gram24_right_eq : splitChild? row27031Orientation.signs box27031_8_gram24_run0 0 0 0 7 (45341255885944) true = box27031_8_gram24_right := by decide +kernel

private def box27031_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram24_left.bind (run row27031Orientation.signs 3 0x907292a7a270))).map Grid.toRows)
private def box27031_8_gram25_run0 : Option (Grid 12) := box27031_8_gram25_run0Rows.map Grid.ofRows
private theorem box27031_8_gram25_run0_eq : (box27031_8_gram24_left.bind (run row27031Orientation.signs 3 0x907292a7a270)) = box27031_8_gram25_run0 := by decide +kernel

private theorem box27031_8_gram25_run : box27031_8_gram24_left.bind (run row27031Orientation.signs 3 0x907292a7a270) = box27031_8_gram25_run0 :=
  box27031_8_gram25_run0_eq

private def box27031_8_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram25_run0 0 0 4 7 (-184002584813056) false).map Grid.toRows)
private def box27031_8_gram25_left : Option (Grid 12) := box27031_8_gram25_leftRows.map Grid.ofRows
private theorem box27031_8_gram25_left_eq : splitChild? row27031Orientation.signs box27031_8_gram25_run0 0 0 4 7 (-184002584813056) false = box27031_8_gram25_left := by decide +kernel

private def box27031_8_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram25_run0 0 0 4 7 (-184002584813056) true).map Grid.toRows)
private def box27031_8_gram25_right : Option (Grid 12) := box27031_8_gram25_rightRows.map Grid.ofRows
private theorem box27031_8_gram25_right_eq : splitChild? row27031Orientation.signs box27031_8_gram25_run0 0 0 4 7 (-184002584813056) true = box27031_8_gram25_right := by decide +kernel

private def box27031_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram25_left.bind (run row27031Orientation.signs 8 0x90319170934071407194917490747140))).map Grid.toRows)
private def box27031_8_gram26_run0 : Option (Grid 12) := box27031_8_gram26_run0Rows.map Grid.ofRows
private theorem box27031_8_gram26_run0_eq : (box27031_8_gram25_left.bind (run row27031Orientation.signs 8 0x90319170934071407194917490747140)) = box27031_8_gram26_run0 := by decide +kernel

private theorem box27031_8_gram26_run : box27031_8_gram25_left.bind (run row27031Orientation.signs 8 0x90319170934071407194917490747140) = box27031_8_gram26_run0 :=
  box27031_8_gram26_run0_eq

def box27031_8_gram26 : Tree 12 := .close 8 0x90319170934071407194917490747140
private theorem box27031_8_gram26_checked : box27031_8_gram26.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram25_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram26_run (by decide +kernel)

private def box27031_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram25_right.bind (run row27031Orientation.signs 2 0xa174a470))).map Grid.toRows)
private def box27031_8_gram27_run0 : Option (Grid 12) := box27031_8_gram27_run0Rows.map Grid.ofRows
private theorem box27031_8_gram27_run0_eq : (box27031_8_gram25_right.bind (run row27031Orientation.signs 2 0xa174a470)) = box27031_8_gram27_run0 := by decide +kernel

private theorem box27031_8_gram27_run : box27031_8_gram25_right.bind (run row27031Orientation.signs 2 0xa174a470) = box27031_8_gram27_run0 :=
  box27031_8_gram27_run0_eq

def box27031_8_gram27 : Tree 12 := .close 2 0xa174a470
private theorem box27031_8_gram27_checked : box27031_8_gram27.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram25_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram27_run (by decide +kernel)

def box27031_8_gram25 : Tree 12 := .split 3 0x907292a7a270 4 7 (-184002584813056) box27031_8_gram26 box27031_8_gram27
private theorem box27031_8_gram25_checked : box27031_8_gram25.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram24_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram25_run box27031_8_gram25_left_eq box27031_8_gram25_right_eq box27031_8_gram26_checked box27031_8_gram27_checked

private theorem box27031_8_gram28_run : box27031_8_gram24_right.bind (run row27031Orientation.signs 0 0x0) = box27031_8_gram24_right :=
  run_from_zero row27031Orientation.signs 0 box27031_8_gram24_right

private def box27031_8_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram24_right 0 0 4 7 (-184002584813056) false).map Grid.toRows)
private def box27031_8_gram28_left : Option (Grid 12) := box27031_8_gram28_leftRows.map Grid.ofRows
private theorem box27031_8_gram28_left_eq : splitChild? row27031Orientation.signs box27031_8_gram24_right 0 0 4 7 (-184002584813056) false = box27031_8_gram28_left := by decide +kernel

private def box27031_8_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram24_right 0 0 4 7 (-184002584813056) true).map Grid.toRows)
private def box27031_8_gram28_right : Option (Grid 12) := box27031_8_gram28_rightRows.map Grid.ofRows
private theorem box27031_8_gram28_right_eq : splitChild? row27031Orientation.signs box27031_8_gram24_right 0 0 4 7 (-184002584813056) true = box27031_8_gram28_right := by decide +kernel

private def box27031_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram28_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194))).map Grid.toRows)
private def box27031_8_gram29_run0 : Option (Grid 12) := box27031_8_gram29_run0Rows.map Grid.ofRows
private theorem box27031_8_gram29_run0_eq : (box27031_8_gram28_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194)) = box27031_8_gram29_run0 := by decide +kernel

private theorem box27031_8_gram29_run : box27031_8_gram28_left.bind (run row27031Orientation.signs 5 0xa471a4707140a4977194) = box27031_8_gram29_run0 :=
  box27031_8_gram29_run0_eq

def box27031_8_gram29 : Tree 12 := .close 5 0xa471a4707140a4977194
private theorem box27031_8_gram29_checked : box27031_8_gram29.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram28_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram29_run (by decide +kernel)

private def box27031_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram28_right.bind (run row27031Orientation.signs 3 0xa471a4707140))).map Grid.toRows)
private def box27031_8_gram30_run0 : Option (Grid 12) := box27031_8_gram30_run0Rows.map Grid.ofRows
private theorem box27031_8_gram30_run0_eq : (box27031_8_gram28_right.bind (run row27031Orientation.signs 3 0xa471a4707140)) = box27031_8_gram30_run0 := by decide +kernel

private theorem box27031_8_gram30_run : box27031_8_gram28_right.bind (run row27031Orientation.signs 3 0xa471a4707140) = box27031_8_gram30_run0 :=
  box27031_8_gram30_run0_eq

def box27031_8_gram30 : Tree 12 := .close 3 0xa471a4707140
private theorem box27031_8_gram30_checked : box27031_8_gram30.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram28_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram30_run (by decide +kernel)

def box27031_8_gram28 : Tree 12 := .split 0 0x0 4 7 (-184002584813056) box27031_8_gram29 box27031_8_gram30
private theorem box27031_8_gram28_checked : box27031_8_gram28.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram24_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram28_run box27031_8_gram28_left_eq box27031_8_gram28_right_eq box27031_8_gram29_checked box27031_8_gram30_checked

def box27031_8_gram24 : Tree 12 := .split 1 0xa130 0 7 (45341255885944) box27031_8_gram25 box27031_8_gram28
private theorem box27031_8_gram24_checked : box27031_8_gram24.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram18_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram24_run box27031_8_gram24_left_eq box27031_8_gram24_right_eq box27031_8_gram25_checked box27031_8_gram28_checked

def box27031_8_gram18 : Tree 12 := .split 2 0xa4977194 0 10 (-136465798394274) box27031_8_gram19 box27031_8_gram24
private theorem box27031_8_gram18_checked : box27031_8_gram18.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram17_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram18_run box27031_8_gram18_left_eq box27031_8_gram18_right_eq box27031_8_gram19_checked box27031_8_gram24_checked

private def box27031_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram17_right.bind (run row27031Orientation.signs 1 0x4270))).map Grid.toRows)
private def box27031_8_gram31_run0 : Option (Grid 12) := box27031_8_gram31_run0Rows.map Grid.ofRows
private theorem box27031_8_gram31_run0_eq : (box27031_8_gram17_right.bind (run row27031Orientation.signs 1 0x4270)) = box27031_8_gram31_run0 := by decide +kernel

private theorem box27031_8_gram31_run : box27031_8_gram17_right.bind (run row27031Orientation.signs 1 0x4270) = box27031_8_gram31_run0 :=
  box27031_8_gram31_run0_eq

private def box27031_8_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram31_run0 0 0 0 10 (-136465798394274) false).map Grid.toRows)
private def box27031_8_gram31_left : Option (Grid 12) := box27031_8_gram31_leftRows.map Grid.ofRows
private theorem box27031_8_gram31_left_eq : splitChild? row27031Orientation.signs box27031_8_gram31_run0 0 0 0 10 (-136465798394274) false = box27031_8_gram31_left := by decide +kernel

private def box27031_8_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram31_run0 0 0 0 10 (-136465798394274) true).map Grid.toRows)
private def box27031_8_gram31_right : Option (Grid 12) := box27031_8_gram31_rightRows.map Grid.ofRows
private theorem box27031_8_gram31_right_eq : splitChild? row27031Orientation.signs box27031_8_gram31_run0 0 0 0 10 (-136465798394274) true = box27031_8_gram31_right := by decide +kernel

private def box27031_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram31_left.bind (run row27031Orientation.signs 12 0x43212140213032102143423132a0a34042a7a470a270a410))).map Grid.toRows)
private def box27031_8_gram32_run0 : Option (Grid 12) := box27031_8_gram32_run0Rows.map Grid.ofRows
private theorem box27031_8_gram32_run0_eq : (box27031_8_gram31_left.bind (run row27031Orientation.signs 12 0x43212140213032102143423132a0a34042a7a470a270a410)) = box27031_8_gram32_run0 := by decide +kernel

private theorem box27031_8_gram32_run : box27031_8_gram31_left.bind (run row27031Orientation.signs 12 0x43212140213032102143423132a0a34042a7a470a270a410) = box27031_8_gram32_run0 :=
  box27031_8_gram32_run0_eq

def box27031_8_gram32 : Tree 12 := .close 12 0x43212140213032102143423132a0a34042a7a470a270a410
private theorem box27031_8_gram32_checked : box27031_8_gram32.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram31_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram32_run (by decide +kernel)

private def box27031_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram31_right.bind (run row27031Orientation.signs 6 0x42a750a7a270a430a130a410))).map Grid.toRows)
private def box27031_8_gram33_run0 : Option (Grid 12) := box27031_8_gram33_run0Rows.map Grid.ofRows
private theorem box27031_8_gram33_run0_eq : (box27031_8_gram31_right.bind (run row27031Orientation.signs 6 0x42a750a7a270a430a130a410)) = box27031_8_gram33_run0 := by decide +kernel

private theorem box27031_8_gram33_run : box27031_8_gram31_right.bind (run row27031Orientation.signs 6 0x42a750a7a270a430a130a410) = box27031_8_gram33_run0 :=
  box27031_8_gram33_run0_eq

private def box27031_8_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram33_run0 0 0 0 7 (45341255885944) false).map Grid.toRows)
private def box27031_8_gram33_left : Option (Grid 12) := box27031_8_gram33_leftRows.map Grid.ofRows
private theorem box27031_8_gram33_left_eq : splitChild? row27031Orientation.signs box27031_8_gram33_run0 0 0 0 7 (45341255885944) false = box27031_8_gram33_left := by decide +kernel

private def box27031_8_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram33_run0 0 0 0 7 (45341255885944) true).map Grid.toRows)
private def box27031_8_gram33_right : Option (Grid 12) := box27031_8_gram33_rightRows.map Grid.ofRows
private theorem box27031_8_gram33_right_eq : splitChild? row27031Orientation.signs box27031_8_gram33_run0 0 0 0 7 (45341255885944) true = box27031_8_gram33_right := by decide +kernel

private def box27031_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram33_left.bind (run row27031Orientation.signs 18 0x7052504154707540542052a7507250417540542052a750a77540542052a750a775a0a270))).map Grid.toRows)
private def box27031_8_gram34_run0 : Option (Grid 12) := box27031_8_gram34_run0Rows.map Grid.ofRows
private theorem box27031_8_gram34_run0_eq : (box27031_8_gram33_left.bind (run row27031Orientation.signs 18 0x7052504154707540542052a7507250417540542052a750a77540542052a750a775a0a270)) = box27031_8_gram34_run0 := by decide +kernel

private theorem box27031_8_gram34_run : box27031_8_gram33_left.bind (run row27031Orientation.signs 18 0x7052504154707540542052a7507250417540542052a750a77540542052a750a775a0a270) = box27031_8_gram34_run0 :=
  box27031_8_gram34_run0_eq

def box27031_8_gram34 : Tree 12 := .close 18 0x7052504154707540542052a7507250417540542052a750a77540542052a750a775a0a270
private theorem box27031_8_gram34_checked : box27031_8_gram34.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram33_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram34_run (by decide +kernel)

private def box27031_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram33_right.bind (run row27031Orientation.signs 9 0x7140713073a471a473a0a470a340a420a270))).map Grid.toRows)
private def box27031_8_gram35_run0 : Option (Grid 12) := box27031_8_gram35_run0Rows.map Grid.ofRows
private theorem box27031_8_gram35_run0_eq : (box27031_8_gram33_right.bind (run row27031Orientation.signs 9 0x7140713073a471a473a0a470a340a420a270)) = box27031_8_gram35_run0 := by decide +kernel

private theorem box27031_8_gram35_run : box27031_8_gram33_right.bind (run row27031Orientation.signs 9 0x7140713073a471a473a0a470a340a420a270) = box27031_8_gram35_run0 :=
  box27031_8_gram35_run0_eq

def box27031_8_gram35 : Tree 12 := .close 9 0x7140713073a471a473a0a470a340a420a270
private theorem box27031_8_gram35_checked : box27031_8_gram35.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram33_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram35_run (by decide +kernel)

def box27031_8_gram33 : Tree 12 := .split 6 0x42a750a7a270a430a130a410 0 7 (45341255885944) box27031_8_gram34 box27031_8_gram35
private theorem box27031_8_gram33_checked : box27031_8_gram33.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram31_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram33_run box27031_8_gram33_left_eq box27031_8_gram33_right_eq box27031_8_gram34_checked box27031_8_gram35_checked

def box27031_8_gram31 : Tree 12 := .split 1 0x4270 0 10 (-136465798394274) box27031_8_gram32 box27031_8_gram33
private theorem box27031_8_gram31_checked : box27031_8_gram31.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram17_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram31_run box27031_8_gram31_left_eq box27031_8_gram31_right_eq box27031_8_gram32_checked box27031_8_gram33_checked

def box27031_8_gram17 : Tree 12 := .split 0 0x0 4 7 (-160892363325204) box27031_8_gram18 box27031_8_gram31
private theorem box27031_8_gram17_checked : box27031_8_gram17.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram16_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram17_run box27031_8_gram17_left_eq box27031_8_gram17_right_eq box27031_8_gram18_checked box27031_8_gram31_checked

private def box27031_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram16_right.bind (run row27031Orientation.signs 1 0x7320))).map Grid.toRows)
private def box27031_8_gram36_run0 : Option (Grid 12) := box27031_8_gram36_run0Rows.map Grid.ofRows
private theorem box27031_8_gram36_run0_eq : (box27031_8_gram16_right.bind (run row27031Orientation.signs 1 0x7320)) = box27031_8_gram36_run0 := by decide +kernel

private theorem box27031_8_gram36_run : box27031_8_gram16_right.bind (run row27031Orientation.signs 1 0x7320) = box27031_8_gram36_run0 :=
  box27031_8_gram36_run0_eq

private def box27031_8_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram36_run0 0 0 4 7 (-160892363325204) false).map Grid.toRows)
private def box27031_8_gram36_left : Option (Grid 12) := box27031_8_gram36_leftRows.map Grid.ofRows
private theorem box27031_8_gram36_left_eq : splitChild? row27031Orientation.signs box27031_8_gram36_run0 0 0 4 7 (-160892363325204) false = box27031_8_gram36_left := by decide +kernel

private def box27031_8_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram36_run0 0 0 4 7 (-160892363325204) true).map Grid.toRows)
private def box27031_8_gram36_right : Option (Grid 12) := box27031_8_gram36_rightRows.map Grid.ofRows
private theorem box27031_8_gram36_right_eq : splitChild? row27031Orientation.signs box27031_8_gram36_run0 0 0 4 7 (-160892363325204) true = box27031_8_gram36_right := by decide +kernel

private def box27031_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram36_left.bind (run row27031Orientation.signs 2 0xa4977194))).map Grid.toRows)
private def box27031_8_gram37_run0 : Option (Grid 12) := box27031_8_gram37_run0Rows.map Grid.ofRows
private theorem box27031_8_gram37_run0_eq : (box27031_8_gram36_left.bind (run row27031Orientation.signs 2 0xa4977194)) = box27031_8_gram37_run0 := by decide +kernel

private theorem box27031_8_gram37_run : box27031_8_gram36_left.bind (run row27031Orientation.signs 2 0xa4977194) = box27031_8_gram37_run0 :=
  box27031_8_gram37_run0_eq

private def box27031_8_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram37_run0 0 0 0 10 (-136465798394274) false).map Grid.toRows)
private def box27031_8_gram37_left : Option (Grid 12) := box27031_8_gram37_leftRows.map Grid.ofRows
private theorem box27031_8_gram37_left_eq : splitChild? row27031Orientation.signs box27031_8_gram37_run0 0 0 0 10 (-136465798394274) false = box27031_8_gram37_left := by decide +kernel

private def box27031_8_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram37_run0 0 0 0 10 (-136465798394274) true).map Grid.toRows)
private def box27031_8_gram37_right : Option (Grid 12) := box27031_8_gram37_rightRows.map Grid.ofRows
private theorem box27031_8_gram37_right_eq : splitChild? row27031Orientation.signs box27031_8_gram37_run0 0 0 0 10 (-136465798394274) true = box27031_8_gram37_right := by decide +kernel

private def box27031_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram37_left.bind (run row27031Orientation.signs 1 0xa340))).map Grid.toRows)
private def box27031_8_gram38_run0 : Option (Grid 12) := box27031_8_gram38_run0Rows.map Grid.ofRows
private theorem box27031_8_gram38_run0_eq : (box27031_8_gram37_left.bind (run row27031Orientation.signs 1 0xa340)) = box27031_8_gram38_run0 := by decide +kernel

private theorem box27031_8_gram38_run : box27031_8_gram37_left.bind (run row27031Orientation.signs 1 0xa340) = box27031_8_gram38_run0 :=
  box27031_8_gram38_run0_eq

private def box27031_8_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram38_run0 0 0 0 7 (91561698861648) false).map Grid.toRows)
private def box27031_8_gram38_left : Option (Grid 12) := box27031_8_gram38_leftRows.map Grid.ofRows
private theorem box27031_8_gram38_left_eq : splitChild? row27031Orientation.signs box27031_8_gram38_run0 0 0 0 7 (91561698861648) false = box27031_8_gram38_left := by decide +kernel

private def box27031_8_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram38_run0 0 0 0 7 (91561698861648) true).map Grid.toRows)
private def box27031_8_gram38_right : Option (Grid 12) := box27031_8_gram38_rightRows.map Grid.ofRows
private theorem box27031_8_gram38_right_eq : splitChild? row27031Orientation.signs box27031_8_gram38_run0 0 0 0 7 (91561698861648) true = box27031_8_gram38_right := by decide +kernel

private def box27031_8_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram38_left.bind (run row27031Orientation.signs 1 0xa130))).map Grid.toRows)
private def box27031_8_gram39_run0 : Option (Grid 12) := box27031_8_gram39_run0Rows.map Grid.ofRows
private theorem box27031_8_gram39_run0_eq : (box27031_8_gram38_left.bind (run row27031Orientation.signs 1 0xa130)) = box27031_8_gram39_run0 := by decide +kernel

private theorem box27031_8_gram39_run : box27031_8_gram38_left.bind (run row27031Orientation.signs 1 0xa130) = box27031_8_gram39_run0 :=
  box27031_8_gram39_run0_eq

private def box27031_8_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram39_run0 0 0 4 7 (-184002584813056) false).map Grid.toRows)
private def box27031_8_gram39_left : Option (Grid 12) := box27031_8_gram39_leftRows.map Grid.ofRows
private theorem box27031_8_gram39_left_eq : splitChild? row27031Orientation.signs box27031_8_gram39_run0 0 0 4 7 (-184002584813056) false = box27031_8_gram39_left := by decide +kernel

private def box27031_8_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram39_run0 0 0 4 7 (-184002584813056) true).map Grid.toRows)
private def box27031_8_gram39_right : Option (Grid 12) := box27031_8_gram39_rightRows.map Grid.ofRows
private theorem box27031_8_gram39_right_eq : splitChild? row27031Orientation.signs box27031_8_gram39_run0 0 0 4 7 (-184002584813056) true = box27031_8_gram39_right := by decide +kernel

private def box27031_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram39_left.bind (run row27031Orientation.signs 4 0xa174a470a4977194))).map Grid.toRows)
private def box27031_8_gram40_run0 : Option (Grid 12) := box27031_8_gram40_run0Rows.map Grid.ofRows
private theorem box27031_8_gram40_run0_eq : (box27031_8_gram39_left.bind (run row27031Orientation.signs 4 0xa174a470a4977194)) = box27031_8_gram40_run0 := by decide +kernel

private theorem box27031_8_gram40_run : box27031_8_gram39_left.bind (run row27031Orientation.signs 4 0xa174a470a4977194) = box27031_8_gram40_run0 :=
  box27031_8_gram40_run0_eq

def box27031_8_gram40 : Tree 12 := .close 4 0xa174a470a4977194
private theorem box27031_8_gram40_checked : box27031_8_gram40.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram39_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram40_run (by decide +kernel)

private def box27031_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram39_right.bind (run row27031Orientation.signs 3 0xa471a4707140))).map Grid.toRows)
private def box27031_8_gram41_run0 : Option (Grid 12) := box27031_8_gram41_run0Rows.map Grid.ofRows
private theorem box27031_8_gram41_run0_eq : (box27031_8_gram39_right.bind (run row27031Orientation.signs 3 0xa471a4707140)) = box27031_8_gram41_run0 := by decide +kernel

private theorem box27031_8_gram41_run : box27031_8_gram39_right.bind (run row27031Orientation.signs 3 0xa471a4707140) = box27031_8_gram41_run0 :=
  box27031_8_gram41_run0_eq

def box27031_8_gram41 : Tree 12 := .close 3 0xa471a4707140
private theorem box27031_8_gram41_checked : box27031_8_gram41.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram39_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram41_run (by decide +kernel)

def box27031_8_gram39 : Tree 12 := .split 1 0xa130 4 7 (-184002584813056) box27031_8_gram40 box27031_8_gram41
private theorem box27031_8_gram39_checked : box27031_8_gram39.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram38_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram39_run box27031_8_gram39_left_eq box27031_8_gram39_right_eq box27031_8_gram40_checked box27031_8_gram41_checked

private def box27031_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram38_right.bind (run row27031Orientation.signs 11 0x4231213032a04230a130a320917432a0a27071407320))).map Grid.toRows)
private def box27031_8_gram42_run0 : Option (Grid 12) := box27031_8_gram42_run0Rows.map Grid.ofRows
private theorem box27031_8_gram42_run0_eq : (box27031_8_gram38_right.bind (run row27031Orientation.signs 11 0x4231213032a04230a130a320917432a0a27071407320)) = box27031_8_gram42_run0 := by decide +kernel

private theorem box27031_8_gram42_run : box27031_8_gram38_right.bind (run row27031Orientation.signs 11 0x4231213032a04230a130a320917432a0a27071407320) = box27031_8_gram42_run0 :=
  box27031_8_gram42_run0_eq

private def box27031_8_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram42_run0 0 0 4 7 (-184002584813056) false).map Grid.toRows)
private def box27031_8_gram42_left : Option (Grid 12) := box27031_8_gram42_leftRows.map Grid.ofRows
private theorem box27031_8_gram42_left_eq : splitChild? row27031Orientation.signs box27031_8_gram42_run0 0 0 4 7 (-184002584813056) false = box27031_8_gram42_left := by decide +kernel

private def box27031_8_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram42_run0 0 0 4 7 (-184002584813056) true).map Grid.toRows)
private def box27031_8_gram42_right : Option (Grid 12) := box27031_8_gram42_rightRows.map Grid.ofRows
private theorem box27031_8_gram42_right_eq : splitChild? row27031Orientation.signs box27031_8_gram42_run0 0 0 4 7 (-184002584813056) true = box27031_8_gram42_right := by decide +kernel

private def box27031_8_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram42_left.bind (run row27031Orientation.signs 23 0x90439372907292a1a971934190313240931042979174907292a1a9719071934173a0a3407140a497719491747140))).map Grid.toRows)
private def box27031_8_gram43_run0 : Option (Grid 12) := box27031_8_gram43_run0Rows.map Grid.ofRows
private theorem box27031_8_gram43_run0_eq : (box27031_8_gram42_left.bind (run row27031Orientation.signs 23 0x90439372907292a1a971934190313240931042979174907292a1a9719071934173a0a3407140a497719491747140)) = box27031_8_gram43_run0 := by decide +kernel

private theorem box27031_8_gram43_run : box27031_8_gram42_left.bind (run row27031Orientation.signs 23 0x90439372907292a1a971934190313240931042979174907292a1a9719071934173a0a3407140a497719491747140) = box27031_8_gram43_run0 :=
  box27031_8_gram43_run0_eq

def box27031_8_gram43 : Tree 12 := .close 23 0x90439372907292a1a971934190313240931042979174907292a1a9719071934173a0a3407140a497719491747140
private theorem box27031_8_gram43_checked : box27031_8_gram43.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram42_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram43_run (by decide +kernel)

private def box27031_8_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram42_right.bind (run row27031Orientation.signs 7 0x72407420429792a1a97142707140))).map Grid.toRows)
private def box27031_8_gram44_run0 : Option (Grid 12) := box27031_8_gram44_run0Rows.map Grid.ofRows
private theorem box27031_8_gram44_run0_eq : (box27031_8_gram42_right.bind (run row27031Orientation.signs 7 0x72407420429792a1a97142707140)) = box27031_8_gram44_run0 := by decide +kernel

private theorem box27031_8_gram44_run : box27031_8_gram42_right.bind (run row27031Orientation.signs 7 0x72407420429792a1a97142707140) = box27031_8_gram44_run0 :=
  box27031_8_gram44_run0_eq

def box27031_8_gram44 : Tree 12 := .close 7 0x72407420429792a1a97142707140
private theorem box27031_8_gram44_checked : box27031_8_gram44.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram42_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram44_run (by decide +kernel)

def box27031_8_gram42 : Tree 12 := .split 11 0x4231213032a04230a130a320917432a0a27071407320 4 7 (-184002584813056) box27031_8_gram43 box27031_8_gram44
private theorem box27031_8_gram42_checked : box27031_8_gram42.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram38_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram42_run box27031_8_gram42_left_eq box27031_8_gram42_right_eq box27031_8_gram43_checked box27031_8_gram44_checked

def box27031_8_gram38 : Tree 12 := .split 1 0xa340 0 7 (91561698861648) box27031_8_gram39 box27031_8_gram42
private theorem box27031_8_gram38_checked : box27031_8_gram38.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram37_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram38_run box27031_8_gram38_left_eq box27031_8_gram38_right_eq box27031_8_gram39_checked box27031_8_gram42_checked

private def box27031_8_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram37_right.bind (run row27031Orientation.signs 1 0xa130))).map Grid.toRows)
private def box27031_8_gram45_run0 : Option (Grid 12) := box27031_8_gram45_run0Rows.map Grid.ofRows
private theorem box27031_8_gram45_run0_eq : (box27031_8_gram37_right.bind (run row27031Orientation.signs 1 0xa130)) = box27031_8_gram45_run0 := by decide +kernel

private theorem box27031_8_gram45_run : box27031_8_gram37_right.bind (run row27031Orientation.signs 1 0xa130) = box27031_8_gram45_run0 :=
  box27031_8_gram45_run0_eq

private def box27031_8_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram45_run0 0 0 0 7 (91561698861648) false).map Grid.toRows)
private def box27031_8_gram45_left : Option (Grid 12) := box27031_8_gram45_leftRows.map Grid.ofRows
private theorem box27031_8_gram45_left_eq : splitChild? row27031Orientation.signs box27031_8_gram45_run0 0 0 0 7 (91561698861648) false = box27031_8_gram45_left := by decide +kernel

private def box27031_8_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram45_run0 0 0 0 7 (91561698861648) true).map Grid.toRows)
private def box27031_8_gram45_right : Option (Grid 12) := box27031_8_gram45_rightRows.map Grid.ofRows
private theorem box27031_8_gram45_right_eq : splitChild? row27031Orientation.signs box27031_8_gram45_run0 0 0 0 7 (91561698861648) true = box27031_8_gram45_right := by decide +kernel

private theorem box27031_8_gram46_run : box27031_8_gram45_left.bind (run row27031Orientation.signs 0 0x0) = box27031_8_gram45_left :=
  run_from_zero row27031Orientation.signs 0 box27031_8_gram45_left

private def box27031_8_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram45_left 0 0 4 7 (-184002584813056) false).map Grid.toRows)
private def box27031_8_gram46_left : Option (Grid 12) := box27031_8_gram46_leftRows.map Grid.ofRows
private theorem box27031_8_gram46_left_eq : splitChild? row27031Orientation.signs box27031_8_gram45_left 0 0 4 7 (-184002584813056) false = box27031_8_gram46_left := by decide +kernel

private def box27031_8_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram45_left 0 0 4 7 (-184002584813056) true).map Grid.toRows)
private def box27031_8_gram46_right : Option (Grid 12) := box27031_8_gram46_rightRows.map Grid.ofRows
private theorem box27031_8_gram46_right_eq : splitChild? row27031Orientation.signs box27031_8_gram45_left 0 0 4 7 (-184002584813056) true = box27031_8_gram46_right := by decide +kernel

private def box27031_8_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram46_left.bind (run row27031Orientation.signs 9 0x9074904190a7a9749174a4717140a4977194))).map Grid.toRows)
private def box27031_8_gram47_run0 : Option (Grid 12) := box27031_8_gram47_run0Rows.map Grid.ofRows
private theorem box27031_8_gram47_run0_eq : (box27031_8_gram46_left.bind (run row27031Orientation.signs 9 0x9074904190a7a9749174a4717140a4977194)) = box27031_8_gram47_run0 := by decide +kernel

private theorem box27031_8_gram47_run : box27031_8_gram46_left.bind (run row27031Orientation.signs 9 0x9074904190a7a9749174a4717140a4977194) = box27031_8_gram47_run0 :=
  box27031_8_gram47_run0_eq

def box27031_8_gram47 : Tree 12 := .close 9 0x9074904190a7a9749174a4717140a4977194
private theorem box27031_8_gram47_checked : box27031_8_gram47.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram46_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram47_run (by decide +kernel)

private def box27031_8_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram46_right.bind (run row27031Orientation.signs 3 0xa471a4707140))).map Grid.toRows)
private def box27031_8_gram48_run0 : Option (Grid 12) := box27031_8_gram48_run0Rows.map Grid.ofRows
private theorem box27031_8_gram48_run0_eq : (box27031_8_gram46_right.bind (run row27031Orientation.signs 3 0xa471a4707140)) = box27031_8_gram48_run0 := by decide +kernel

private theorem box27031_8_gram48_run : box27031_8_gram46_right.bind (run row27031Orientation.signs 3 0xa471a4707140) = box27031_8_gram48_run0 :=
  box27031_8_gram48_run0_eq

def box27031_8_gram48 : Tree 12 := .close 3 0xa471a4707140
private theorem box27031_8_gram48_checked : box27031_8_gram48.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram46_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram48_run (by decide +kernel)

def box27031_8_gram46 : Tree 12 := .split 0 0x0 4 7 (-184002584813056) box27031_8_gram47 box27031_8_gram48
private theorem box27031_8_gram46_checked : box27031_8_gram46.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram45_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram46_run box27031_8_gram46_left_eq box27031_8_gram46_right_eq box27031_8_gram47_checked box27031_8_gram48_checked

private def box27031_8_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram45_right.bind (run row27031Orientation.signs 3 0x213032a0a270))).map Grid.toRows)
private def box27031_8_gram49_run0 : Option (Grid 12) := box27031_8_gram49_run0Rows.map Grid.ofRows
private theorem box27031_8_gram49_run0_eq : (box27031_8_gram45_right.bind (run row27031Orientation.signs 3 0x213032a0a270)) = box27031_8_gram49_run0 := by decide +kernel

private theorem box27031_8_gram49_run : box27031_8_gram45_right.bind (run row27031Orientation.signs 3 0x213032a0a270) = box27031_8_gram49_run0 :=
  box27031_8_gram49_run0_eq

private def box27031_8_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram49_run0 0 0 4 7 (-184002584813056) false).map Grid.toRows)
private def box27031_8_gram49_left : Option (Grid 12) := box27031_8_gram49_leftRows.map Grid.ofRows
private theorem box27031_8_gram49_left_eq : splitChild? row27031Orientation.signs box27031_8_gram49_run0 0 0 4 7 (-184002584813056) false = box27031_8_gram49_left := by decide +kernel

private def box27031_8_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram49_run0 0 0 4 7 (-184002584813056) true).map Grid.toRows)
private def box27031_8_gram49_right : Option (Grid 12) := box27031_8_gram49_rightRows.map Grid.ofRows
private theorem box27031_8_gram49_right_eq : splitChild? row27031Orientation.signs box27031_8_gram49_run0 0 0 4 7 (-184002584813056) true = box27031_8_gram49_right := by decide +kernel

private def box27031_8_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram49_left.bind (run row27031Orientation.signs 13 0x93109074907292a1a971934190412130917432a0a34071407194))).map Grid.toRows)
private def box27031_8_gram50_run0 : Option (Grid 12) := box27031_8_gram50_run0Rows.map Grid.ofRows
private theorem box27031_8_gram50_run0_eq : (box27031_8_gram49_left.bind (run row27031Orientation.signs 13 0x93109074907292a1a971934190412130917432a0a34071407194)) = box27031_8_gram50_run0 := by decide +kernel

private theorem box27031_8_gram50_run : box27031_8_gram49_left.bind (run row27031Orientation.signs 13 0x93109074907292a1a971934190412130917432a0a34071407194) = box27031_8_gram50_run0 :=
  box27031_8_gram50_run0_eq

def box27031_8_gram50 : Tree 12 := .close 13 0x93109074907292a1a971934190412130917432a0a34071407194
private theorem box27031_8_gram50_checked : box27031_8_gram50.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram49_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram50_run (by decide +kernel)

private def box27031_8_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram49_right.bind (run row27031Orientation.signs 16 0x90439372907292a1a9719071934173a032a0a340a1309174a074a47173417140))).map Grid.toRows)
private def box27031_8_gram51_run0 : Option (Grid 12) := box27031_8_gram51_run0Rows.map Grid.ofRows
private theorem box27031_8_gram51_run0_eq : (box27031_8_gram49_right.bind (run row27031Orientation.signs 16 0x90439372907292a1a9719071934173a032a0a340a1309174a074a47173417140)) = box27031_8_gram51_run0 := by decide +kernel

private theorem box27031_8_gram51_run : box27031_8_gram49_right.bind (run row27031Orientation.signs 16 0x90439372907292a1a9719071934173a032a0a340a1309174a074a47173417140) = box27031_8_gram51_run0 :=
  box27031_8_gram51_run0_eq

def box27031_8_gram51 : Tree 12 := .close 16 0x90439372907292a1a9719071934173a032a0a340a1309174a074a47173417140
private theorem box27031_8_gram51_checked : box27031_8_gram51.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram49_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram51_run (by decide +kernel)

def box27031_8_gram49 : Tree 12 := .split 3 0x213032a0a270 4 7 (-184002584813056) box27031_8_gram50 box27031_8_gram51
private theorem box27031_8_gram49_checked : box27031_8_gram49.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram45_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram49_run box27031_8_gram49_left_eq box27031_8_gram49_right_eq box27031_8_gram50_checked box27031_8_gram51_checked

def box27031_8_gram45 : Tree 12 := .split 1 0xa130 0 7 (91561698861648) box27031_8_gram46 box27031_8_gram49
private theorem box27031_8_gram45_checked : box27031_8_gram45.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram37_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram45_run box27031_8_gram45_left_eq box27031_8_gram45_right_eq box27031_8_gram46_checked box27031_8_gram49_checked

def box27031_8_gram37 : Tree 12 := .split 2 0xa4977194 0 10 (-136465798394274) box27031_8_gram38 box27031_8_gram45
private theorem box27031_8_gram37_checked : box27031_8_gram37.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram36_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram37_run box27031_8_gram37_left_eq box27031_8_gram37_right_eq box27031_8_gram38_checked box27031_8_gram45_checked

private theorem box27031_8_gram52_run : box27031_8_gram36_right.bind (run row27031Orientation.signs 0 0x0) = box27031_8_gram36_right :=
  run_from_zero row27031Orientation.signs 0 box27031_8_gram36_right

private def box27031_8_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram36_right 0 0 0 10 (-136465798394274) false).map Grid.toRows)
private def box27031_8_gram52_left : Option (Grid 12) := box27031_8_gram52_leftRows.map Grid.ofRows
private theorem box27031_8_gram52_left_eq : splitChild? row27031Orientation.signs box27031_8_gram36_right 0 0 0 10 (-136465798394274) false = box27031_8_gram52_left := by decide +kernel

private def box27031_8_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram36_right 0 0 0 10 (-136465798394274) true).map Grid.toRows)
private def box27031_8_gram52_right : Option (Grid 12) := box27031_8_gram52_rightRows.map Grid.ofRows
private theorem box27031_8_gram52_right_eq : splitChild? row27031Orientation.signs box27031_8_gram36_right 0 0 0 10 (-136465798394274) true = box27031_8_gram52_right := by decide +kernel

private def box27031_8_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram52_left.bind (run row27031Orientation.signs 19 0x43214270324042a721437042423132a0a2304230213042a7a34132a0a470a270a130a410a310))).map Grid.toRows)
private def box27031_8_gram53_run0 : Option (Grid 12) := box27031_8_gram53_run0Rows.map Grid.ofRows
private theorem box27031_8_gram53_run0_eq : (box27031_8_gram52_left.bind (run row27031Orientation.signs 19 0x43214270324042a721437042423132a0a2304230213042a7a34132a0a470a270a130a410a310)) = box27031_8_gram53_run0 := by decide +kernel

private theorem box27031_8_gram53_run : box27031_8_gram52_left.bind (run row27031Orientation.signs 19 0x43214270324042a721437042423132a0a2304230213042a7a34132a0a470a270a130a410a310) = box27031_8_gram53_run0 :=
  box27031_8_gram53_run0_eq

def box27031_8_gram53 : Tree 12 := .close 19 0x43214270324042a721437042423132a0a2304230213042a7a34132a0a470a270a130a410a310
private theorem box27031_8_gram53_checked : box27031_8_gram53.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram52_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram53_run (by decide +kernel)

private def box27031_8_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram52_right.bind (run row27031Orientation.signs 5 0x423032a0a270a410a310))).map Grid.toRows)
private def box27031_8_gram54_run0 : Option (Grid 12) := box27031_8_gram54_run0Rows.map Grid.ofRows
private theorem box27031_8_gram54_run0_eq : (box27031_8_gram52_right.bind (run row27031Orientation.signs 5 0x423032a0a270a410a310)) = box27031_8_gram54_run0 := by decide +kernel

private theorem box27031_8_gram54_run : box27031_8_gram52_right.bind (run row27031Orientation.signs 5 0x423032a0a270a410a310) = box27031_8_gram54_run0 :=
  box27031_8_gram54_run0_eq

private def box27031_8_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram54_run0 0 0 0 7 (91561698861648) false).map Grid.toRows)
private def box27031_8_gram54_left : Option (Grid 12) := box27031_8_gram54_leftRows.map Grid.ofRows
private theorem box27031_8_gram54_left_eq : splitChild? row27031Orientation.signs box27031_8_gram54_run0 0 0 0 7 (91561698861648) false = box27031_8_gram54_left := by decide +kernel

private def box27031_8_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram54_run0 0 0 0 7 (91561698861648) true).map Grid.toRows)
private def box27031_8_gram54_right : Option (Grid 12) := box27031_8_gram54_rightRows.map Grid.ofRows
private theorem box27031_8_gram54_right_eq : splitChild? row27031Orientation.signs box27031_8_gram54_run0 0 0 0 7 (91561698861648) true = box27031_8_gram54_right := by decide +kernel

private def box27031_8_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram54_left.bind (run row27031Orientation.signs 16 0x874187a084a0a4707140742080a787a0427042317130213042a773a032a0a270))).map Grid.toRows)
private def box27031_8_gram55_run0 : Option (Grid 12) := box27031_8_gram55_run0Rows.map Grid.ofRows
private theorem box27031_8_gram55_run0_eq : (box27031_8_gram54_left.bind (run row27031Orientation.signs 16 0x874187a084a0a4707140742080a787a0427042317130213042a773a032a0a270)) = box27031_8_gram55_run0 := by decide +kernel

private theorem box27031_8_gram55_run : box27031_8_gram54_left.bind (run row27031Orientation.signs 16 0x874187a084a0a4707140742080a787a0427042317130213042a773a032a0a270) = box27031_8_gram55_run0 :=
  box27031_8_gram55_run0_eq

def box27031_8_gram55 : Tree 12 := .close 16 0x874187a084a0a4707140742080a787a0427042317130213042a773a032a0a270
private theorem box27031_8_gram55_checked : box27031_8_gram55.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram54_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram55_run (by decide +kernel)

private def box27031_8_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram54_right.bind (run row27031Orientation.signs 4 0xa430a130a320a270))).map Grid.toRows)
private def box27031_8_gram56_run0 : Option (Grid 12) := box27031_8_gram56_run0Rows.map Grid.ofRows
private theorem box27031_8_gram56_run0_eq : (box27031_8_gram54_right.bind (run row27031Orientation.signs 4 0xa430a130a320a270)) = box27031_8_gram56_run0 := by decide +kernel

private theorem box27031_8_gram56_run : box27031_8_gram54_right.bind (run row27031Orientation.signs 4 0xa430a130a320a270) = box27031_8_gram56_run0 :=
  box27031_8_gram56_run0_eq

private def box27031_8_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram56_run0 0 0 4 7 (-137782141837352) false).map Grid.toRows)
private def box27031_8_gram56_left : Option (Grid 12) := box27031_8_gram56_leftRows.map Grid.ofRows
private theorem box27031_8_gram56_left_eq : splitChild? row27031Orientation.signs box27031_8_gram56_run0 0 0 4 7 (-137782141837352) false = box27031_8_gram56_left := by decide +kernel

private def box27031_8_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram56_run0 0 0 4 7 (-137782141837352) true).map Grid.toRows)
private def box27031_8_gram56_right : Option (Grid 12) := box27031_8_gram56_rightRows.map Grid.ofRows
private theorem box27031_8_gram56_right_eq : splitChild? row27031Orientation.signs box27031_8_gram56_run0 0 0 4 7 (-137782141837352) true = box27031_8_gram56_right := by decide +kernel

private def box27031_8_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram56_left.bind (run row27031Orientation.signs 5 0xa074a4717140a4977194))).map Grid.toRows)
private def box27031_8_gram57_run0 : Option (Grid 12) := box27031_8_gram57_run0Rows.map Grid.ofRows
private theorem box27031_8_gram57_run0_eq : (box27031_8_gram56_left.bind (run row27031Orientation.signs 5 0xa074a4717140a4977194)) = box27031_8_gram57_run0 := by decide +kernel

private theorem box27031_8_gram57_run : box27031_8_gram56_left.bind (run row27031Orientation.signs 5 0xa074a4717140a4977194) = box27031_8_gram57_run0 :=
  box27031_8_gram57_run0_eq

def box27031_8_gram57 : Tree 12 := .close 5 0xa074a4717140a4977194
private theorem box27031_8_gram57_checked : box27031_8_gram57.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram56_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram57_run (by decide +kernel)

private def box27031_8_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram56_right.bind (run row27031Orientation.signs 2 0x74a0a470))).map Grid.toRows)
private def box27031_8_gram58_run0 : Option (Grid 12) := box27031_8_gram58_run0Rows.map Grid.ofRows
private theorem box27031_8_gram58_run0_eq : (box27031_8_gram56_right.bind (run row27031Orientation.signs 2 0x74a0a470)) = box27031_8_gram58_run0 := by decide +kernel

private theorem box27031_8_gram58_run : box27031_8_gram56_right.bind (run row27031Orientation.signs 2 0x74a0a470) = box27031_8_gram58_run0 :=
  box27031_8_gram58_run0_eq

def box27031_8_gram58 : Tree 12 := .close 2 0x74a0a470
private theorem box27031_8_gram58_checked : box27031_8_gram58.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram56_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram58_run (by decide +kernel)

def box27031_8_gram56 : Tree 12 := .split 4 0xa430a130a320a270 4 7 (-137782141837352) box27031_8_gram57 box27031_8_gram58
private theorem box27031_8_gram56_checked : box27031_8_gram56.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram54_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram56_run box27031_8_gram56_left_eq box27031_8_gram56_right_eq box27031_8_gram57_checked box27031_8_gram58_checked

def box27031_8_gram54 : Tree 12 := .split 5 0x423032a0a270a410a310 0 7 (91561698861648) box27031_8_gram55 box27031_8_gram56
private theorem box27031_8_gram54_checked : box27031_8_gram54.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram52_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram54_run box27031_8_gram54_left_eq box27031_8_gram54_right_eq box27031_8_gram55_checked box27031_8_gram56_checked

def box27031_8_gram52 : Tree 12 := .split 0 0x0 0 10 (-136465798394274) box27031_8_gram53 box27031_8_gram54
private theorem box27031_8_gram52_checked : box27031_8_gram52.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram36_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram52_run box27031_8_gram52_left_eq box27031_8_gram52_right_eq box27031_8_gram53_checked box27031_8_gram54_checked

def box27031_8_gram36 : Tree 12 := .split 1 0x7320 4 7 (-160892363325204) box27031_8_gram37 box27031_8_gram52
private theorem box27031_8_gram36_checked : box27031_8_gram36.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram16_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram36_run box27031_8_gram36_left_eq box27031_8_gram36_right_eq box27031_8_gram37_checked box27031_8_gram52_checked

def box27031_8_gram16 : Tree 12 := .split 0 0x0 0 7 (68451477373796) box27031_8_gram17 box27031_8_gram36
private theorem box27031_8_gram16_checked : box27031_8_gram16.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram16_run box27031_8_gram16_left_eq box27031_8_gram16_right_eq box27031_8_gram17_checked box27031_8_gram36_checked

def box27031_8_gram4 : Tree 12 := .split 0 0x0 0 10 (-160014801029819) box27031_8_gram5 box27031_8_gram16
private theorem box27031_8_gram4_checked : box27031_8_gram4.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram3_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram4_run box27031_8_gram4_left_eq box27031_8_gram4_right_eq box27031_8_gram5_checked box27031_8_gram16_checked

private theorem box27031_8_gram59_run : box27031_8_gram3_right.bind (run row27031Orientation.signs 0 0x0) = box27031_8_gram3_right :=
  run_from_zero row27031Orientation.signs 0 box27031_8_gram3_right

private def box27031_8_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram3_right 0 0 0 10 (-160014801029819) false).map Grid.toRows)
private def box27031_8_gram59_left : Option (Grid 12) := box27031_8_gram59_leftRows.map Grid.ofRows
private theorem box27031_8_gram59_left_eq : splitChild? row27031Orientation.signs box27031_8_gram3_right 0 0 0 10 (-160014801029819) false = box27031_8_gram59_left := by decide +kernel

private def box27031_8_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram3_right 0 0 0 10 (-160014801029819) true).map Grid.toRows)
private def box27031_8_gram59_right : Option (Grid 12) := box27031_8_gram59_rightRows.map Grid.ofRows
private theorem box27031_8_gram59_right_eq : splitChild? row27031Orientation.signs box27031_8_gram3_right 0 0 0 10 (-160014801029819) true = box27031_8_gram59_right := by decide +kernel

private def box27031_8_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram59_left.bind (run row27031Orientation.signs 29 0x3021215052403240214042304210321042a72143a4713250213052a742a771a4a47132507540a2305410521071a450a1a34171a0a130a320a410))).map Grid.toRows)
private def box27031_8_gram60_run0 : Option (Grid 12) := box27031_8_gram60_run0Rows.map Grid.ofRows
private theorem box27031_8_gram60_run0_eq : (box27031_8_gram59_left.bind (run row27031Orientation.signs 29 0x3021215052403240214042304210321042a72143a4713250213052a742a771a4a47132507540a2305410521071a450a1a34171a0a130a320a410)) = box27031_8_gram60_run0 := by decide +kernel

private theorem box27031_8_gram60_run : box27031_8_gram59_left.bind (run row27031Orientation.signs 29 0x3021215052403240214042304210321042a72143a4713250213052a742a771a4a47132507540a2305410521071a450a1a34171a0a130a320a410) = box27031_8_gram60_run0 :=
  box27031_8_gram60_run0_eq

def box27031_8_gram60 : Tree 12 := .close 29 0x3021215052403240214042304210321042a72143a4713250213052a742a771a4a47132507540a2305410521071a450a1a34171a0a130a320a410
private theorem box27031_8_gram60_checked : box27031_8_gram60.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram59_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram60_run (by decide +kernel)

private def box27031_8_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram59_right.bind (run row27031Orientation.signs 2 0xa130a410))).map Grid.toRows)
private def box27031_8_gram61_run0 : Option (Grid 12) := box27031_8_gram61_run0Rows.map Grid.ofRows
private theorem box27031_8_gram61_run0_eq : (box27031_8_gram59_right.bind (run row27031Orientation.signs 2 0xa130a410)) = box27031_8_gram61_run0 := by decide +kernel

private theorem box27031_8_gram61_run : box27031_8_gram59_right.bind (run row27031Orientation.signs 2 0xa130a410) = box27031_8_gram61_run0 :=
  box27031_8_gram61_run0_eq

private def box27031_8_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram61_run0 0 0 0 7 (68451477373796) false).map Grid.toRows)
private def box27031_8_gram61_left : Option (Grid 12) := box27031_8_gram61_leftRows.map Grid.ofRows
private theorem box27031_8_gram61_left_eq : splitChild? row27031Orientation.signs box27031_8_gram61_run0 0 0 0 7 (68451477373796) false = box27031_8_gram61_left := by decide +kernel

private def box27031_8_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram61_run0 0 0 0 7 (68451477373796) true).map Grid.toRows)
private def box27031_8_gram61_right : Option (Grid 12) := box27031_8_gram61_rightRows.map Grid.ofRows
private theorem box27031_8_gram61_right_eq : splitChild? row27031Orientation.signs box27031_8_gram61_run0 0 0 0 7 (68451477373796) true = box27031_8_gram61_right := by decide +kernel

private def box27031_8_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram61_left.bind (run row27031Orientation.signs 14 0xa074704374a1a471734173a0a34071407130734173a0a47071407120))).map Grid.toRows)
private def box27031_8_gram62_run0 : Option (Grid 12) := box27031_8_gram62_run0Rows.map Grid.ofRows
private theorem box27031_8_gram62_run0_eq : (box27031_8_gram61_left.bind (run row27031Orientation.signs 14 0xa074704374a1a471734173a0a34071407130734173a0a47071407120)) = box27031_8_gram62_run0 := by decide +kernel

private theorem box27031_8_gram62_run : box27031_8_gram61_left.bind (run row27031Orientation.signs 14 0xa074704374a1a471734173a0a34071407130734173a0a47071407120) = box27031_8_gram62_run0 :=
  box27031_8_gram62_run0_eq

def box27031_8_gram62 : Tree 12 := .close 14 0xa074704374a1a471734173a0a34071407130734173a0a47071407120
private theorem box27031_8_gram62_checked : box27031_8_gram62.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram61_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram62_run (by decide +kernel)

private def box27031_8_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram61_right.bind (run row27031Orientation.signs 7 0x7120213073a032a0a340a470a270))).map Grid.toRows)
private def box27031_8_gram63_run0 : Option (Grid 12) := box27031_8_gram63_run0Rows.map Grid.ofRows
private theorem box27031_8_gram63_run0_eq : (box27031_8_gram61_right.bind (run row27031Orientation.signs 7 0x7120213073a032a0a340a470a270)) = box27031_8_gram63_run0 := by decide +kernel

private theorem box27031_8_gram63_run : box27031_8_gram61_right.bind (run row27031Orientation.signs 7 0x7120213073a032a0a340a470a270) = box27031_8_gram63_run0 :=
  box27031_8_gram63_run0_eq

private def box27031_8_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram63_run0 0 0 4 7 (-68451477373796) false).map Grid.toRows)
private def box27031_8_gram63_left : Option (Grid 12) := box27031_8_gram63_leftRows.map Grid.ofRows
private theorem box27031_8_gram63_left_eq : splitChild? row27031Orientation.signs box27031_8_gram63_run0 0 0 4 7 (-68451477373796) false = box27031_8_gram63_left := by decide +kernel

private def box27031_8_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27031Orientation.signs box27031_8_gram63_run0 0 0 4 7 (-68451477373796) true).map Grid.toRows)
private def box27031_8_gram63_right : Option (Grid 12) := box27031_8_gram63_rightRows.map Grid.ofRows
private theorem box27031_8_gram63_right_eq : splitChild? row27031Orientation.signs box27031_8_gram63_run0 0 0 4 7 (-68451477373796) true = box27031_8_gram63_right := by decide +kernel

private def box27031_8_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram63_left.bind (run row27031Orientation.signs 10 0x712021a7a1737143734073a0a3407341a4707140))).map Grid.toRows)
private def box27031_8_gram64_run0 : Option (Grid 12) := box27031_8_gram64_run0Rows.map Grid.ofRows
private theorem box27031_8_gram64_run0_eq : (box27031_8_gram63_left.bind (run row27031Orientation.signs 10 0x712021a7a1737143734073a0a3407341a4707140)) = box27031_8_gram64_run0 := by decide +kernel

private theorem box27031_8_gram64_run : box27031_8_gram63_left.bind (run row27031Orientation.signs 10 0x712021a7a1737143734073a0a3407341a4707140) = box27031_8_gram64_run0 :=
  box27031_8_gram64_run0_eq

def box27031_8_gram64 : Tree 12 := .close 10 0x712021a7a1737143734073a0a3407341a4707140
private theorem box27031_8_gram64_checked : box27031_8_gram64.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram63_left = true :=
  Tree.checkToFrom_close_eq box27031_8_gram64_run (by decide +kernel)

private def box27031_8_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27031_8_gram63_right.bind (run row27031Orientation.signs 3 0x743173407140))).map Grid.toRows)
private def box27031_8_gram65_run0 : Option (Grid 12) := box27031_8_gram65_run0Rows.map Grid.ofRows
private theorem box27031_8_gram65_run0_eq : (box27031_8_gram63_right.bind (run row27031Orientation.signs 3 0x743173407140)) = box27031_8_gram65_run0 := by decide +kernel

private theorem box27031_8_gram65_run : box27031_8_gram63_right.bind (run row27031Orientation.signs 3 0x743173407140) = box27031_8_gram65_run0 :=
  box27031_8_gram65_run0_eq

def box27031_8_gram65 : Tree 12 := .close 3 0x743173407140
private theorem box27031_8_gram65_checked : box27031_8_gram65.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram63_right = true :=
  Tree.checkToFrom_close_eq box27031_8_gram65_run (by decide +kernel)

def box27031_8_gram63 : Tree 12 := .split 7 0x7120213073a032a0a340a470a270 4 7 (-68451477373796) box27031_8_gram64 box27031_8_gram65
private theorem box27031_8_gram63_checked : box27031_8_gram63.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram61_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram63_run box27031_8_gram63_left_eq box27031_8_gram63_right_eq box27031_8_gram64_checked box27031_8_gram65_checked

def box27031_8_gram61 : Tree 12 := .split 2 0xa130a410 0 7 (68451477373796) box27031_8_gram62 box27031_8_gram63
private theorem box27031_8_gram61_checked : box27031_8_gram61.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram59_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram61_run box27031_8_gram61_left_eq box27031_8_gram61_right_eq box27031_8_gram62_checked box27031_8_gram63_checked

def box27031_8_gram59 : Tree 12 := .split 0 0x0 0 10 (-160014801029819) box27031_8_gram60 box27031_8_gram61
private theorem box27031_8_gram59_checked : box27031_8_gram59.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box27031_8_gram59_run box27031_8_gram59_left_eq box27031_8_gram59_right_eq box27031_8_gram60_checked box27031_8_gram61_checked

def box27031_8_gram3 : Tree 12 := .split 0 0x0 4 7 (-114671920349500) box27031_8_gram4 box27031_8_gram59
theorem box27031_8_gram3_checked : box27031_8_gram3.checkToFrom row27031Orientation.signs (fun _ => false) box27031_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box27031_8_gram3_run box27031_8_gram3_left_eq box27031_8_gram3_right_eq box27031_8_gram4_checked box27031_8_gram59_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
