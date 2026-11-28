module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box07.Bounds

/-! # Gram checks for row 20987 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box20987_7_gram17_run : box20987_7_gram16_left.bind (run row20987Orientation.signs 0 0x0) = box20987_7_gram16_left :=
  run_from_zero row20987Orientation.signs 0 box20987_7_gram16_left

private def box20987_7_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_7_gram16_left 0 0 0 7 (78598446219457) false).map Grid.toRows)
private def box20987_7_gram17_left : Option (Grid 12) := box20987_7_gram17_leftRows.map Grid.ofRows
private theorem box20987_7_gram17_left_eq : splitChild? row20987Orientation.signs box20987_7_gram16_left 0 0 0 7 (78598446219457) false = box20987_7_gram17_left := by decide +kernel

private def box20987_7_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_7_gram16_left 0 0 0 7 (78598446219457) true).map Grid.toRows)
private def box20987_7_gram17_right : Option (Grid 12) := box20987_7_gram17_rightRows.map Grid.ofRows
private theorem box20987_7_gram17_right_eq : splitChild? row20987Orientation.signs box20987_7_gram16_left 0 0 0 7 (78598446219457) true = box20987_7_gram17_right := by decide +kernel

private def box20987_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_7_gram17_left.bind (run row20987Orientation.signs 3 0x754154707130))).map Grid.toRows)
private def box20987_7_gram18_run0 : Option (Grid 12) := box20987_7_gram18_run0Rows.map Grid.ofRows
private theorem box20987_7_gram18_run0_eq : (box20987_7_gram17_left.bind (run row20987Orientation.signs 3 0x754154707130)) = box20987_7_gram18_run0 := by decide +kernel

private theorem box20987_7_gram18_run : box20987_7_gram17_left.bind (run row20987Orientation.signs 3 0x754154707130) = box20987_7_gram18_run0 :=
  box20987_7_gram18_run0_eq

def box20987_7_gram18 : Tree 12 := .close 3 0x754154707130
private theorem box20987_7_gram18_checked : box20987_7_gram18.checkToFrom row20987Orientation.signs (fun _ => false) box20987_7_gram17_left = true :=
  Tree.checkToFrom_close_eq box20987_7_gram18_run (by decide +kernel)

private theorem box20987_7_gram19_run : box20987_7_gram17_right.bind (run row20987Orientation.signs 0 0x0) = box20987_7_gram17_right :=
  run_from_zero row20987Orientation.signs 0 box20987_7_gram17_right

private def box20987_7_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_7_gram17_right 0 0 0 11 (98182616059576) false).map Grid.toRows)
private def box20987_7_gram19_left : Option (Grid 12) := box20987_7_gram19_leftRows.map Grid.ofRows
private theorem box20987_7_gram19_left_eq : splitChild? row20987Orientation.signs box20987_7_gram17_right 0 0 0 11 (98182616059576) false = box20987_7_gram19_left := by decide +kernel

private def box20987_7_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_7_gram17_right 0 0 0 11 (98182616059576) true).map Grid.toRows)
private def box20987_7_gram19_right : Option (Grid 12) := box20987_7_gram19_rightRows.map Grid.ofRows
private theorem box20987_7_gram19_right_eq : splitChild? row20987Orientation.signs box20987_7_gram17_right 0 0 0 11 (98182616059576) true = box20987_7_gram19_right := by decide +kernel

private def box20987_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_7_gram19_left.bind (run row20987Orientation.signs 2 0xb672b270))).map Grid.toRows)
private def box20987_7_gram20_run0 : Option (Grid 12) := box20987_7_gram20_run0Rows.map Grid.ofRows
private theorem box20987_7_gram20_run0_eq : (box20987_7_gram19_left.bind (run row20987Orientation.signs 2 0xb672b270)) = box20987_7_gram20_run0 := by decide +kernel

private theorem box20987_7_gram20_run : box20987_7_gram19_left.bind (run row20987Orientation.signs 2 0xb672b270) = box20987_7_gram20_run0 :=
  box20987_7_gram20_run0_eq

private def box20987_7_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_7_gram20_run0 0 0 0 7 (105129561647180) false).map Grid.toRows)
private def box20987_7_gram20_left : Option (Grid 12) := box20987_7_gram20_leftRows.map Grid.ofRows
private theorem box20987_7_gram20_left_eq : splitChild? row20987Orientation.signs box20987_7_gram20_run0 0 0 0 7 (105129561647180) false = box20987_7_gram20_left := by decide +kernel

private def box20987_7_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_7_gram20_run0 0 0 0 7 (105129561647180) true).map Grid.toRows)
private def box20987_7_gram20_right : Option (Grid 12) := box20987_7_gram20_rightRows.map Grid.ofRows
private theorem box20987_7_gram20_right_eq : splitChild? row20987Orientation.signs box20987_7_gram20_run0 0 0 0 7 (105129561647180) true = box20987_7_gram20_right := by decide +kernel

private def box20987_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_7_gram20_left.bind (run row20987Orientation.signs 32 0x98a69875967565749873867385736372987196719371537187b086b076406340714093b893b797b591b59175b5747154705480b380736052b4705470b370b540b140657450747354705453415041b4705470b4607540547150717541b670764071407130))).map Grid.toRows)
private def box20987_7_gram21_run0 : Option (Grid 12) := box20987_7_gram21_run0Rows.map Grid.ofRows
private theorem box20987_7_gram21_run0_eq : (box20987_7_gram20_left.bind (run row20987Orientation.signs 32 0x98a69875967565749873867385736372987196719371537187b086b076406340714093b893b797b591b59175b5747154705480b380736052b4705470b370b540b140657450747354705453415041b4705470b4607540547150717541b670764071407130)) = box20987_7_gram21_run0 := by decide +kernel

private def box20987_7_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_7_gram21_run0.bind (run row20987Orientation.signs 18 0x98a69875967565749873867385736372987196719371537187b086b076406340714093b8))).map Grid.toRows)
private def box20987_7_gram21_run32 : Option (Grid 12) := box20987_7_gram21_run32Rows.map Grid.ofRows
private theorem box20987_7_gram21_run32_eq : (box20987_7_gram21_run0.bind (run row20987Orientation.signs 18 0x98a69875967565749873867385736372987196719371537187b086b076406340714093b8)) = box20987_7_gram21_run32 := by decide +kernel

private theorem box20987_7_gram21_run : box20987_7_gram20_left.bind (run row20987Orientation.signs 50 0x98a69875967565749873867385736372987196719371537187b086b076406340714093b893b797b591b59175b5747154705480b380736052b4705470b370b540b140657450747354705453415041b4705470b4607540547150717541b670764071407130) = box20987_7_gram21_run32 :=
  run_from_eq row20987Orientation.signs 32 18 0x98a69875967565749873867385736372987196719371537187b086b076406340714093b893b797b591b59175b5747154705480b380736052b4705470b370b540b140657450747354705453415041b4705470b4607540547150717541b670764071407130 box20987_7_gram21_run0_eq (box20987_7_gram21_run32_eq)

def box20987_7_gram21 : Tree 12 := .close 50 0x98a69875967565749873867385736372987196719371537187b086b076406340714093b893b797b591b59175b5747154705480b380736052b4705470b370b540b140657450747354705453415041b4705470b4607540547150717541b670764071407130
private theorem box20987_7_gram21_checked : box20987_7_gram21.checkToFrom row20987Orientation.signs (fun _ => false) box20987_7_gram20_left = true :=
  Tree.checkToFrom_close_eq box20987_7_gram21_run (by decide +kernel)

private theorem box20987_7_gram22_run : box20987_7_gram20_right.bind (run row20987Orientation.signs 0 0x0) = box20987_7_gram20_right :=
  run_from_zero row20987Orientation.signs 0 box20987_7_gram20_right

private def box20987_7_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_7_gram20_right 0 0 0 11 (80089157003843) false).map Grid.toRows)
private def box20987_7_gram22_left : Option (Grid 12) := box20987_7_gram22_leftRows.map Grid.ofRows
private theorem box20987_7_gram22_left_eq : splitChild? row20987Orientation.signs box20987_7_gram20_right 0 0 0 11 (80089157003843) false = box20987_7_gram22_left := by decide +kernel

private def box20987_7_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_7_gram20_right 0 0 0 11 (80089157003843) true).map Grid.toRows)
private def box20987_7_gram22_right : Option (Grid 12) := box20987_7_gram22_rightRows.map Grid.ofRows
private theorem box20987_7_gram22_right_eq : splitChild? row20987Orientation.signs box20987_7_gram20_right 0 0 0 11 (80089157003843) true = box20987_7_gram22_right := by decide +kernel

private def box20987_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_7_gram22_left.bind (run row20987Orientation.signs 21 0x73646072703232b0b370b2707640b1306072703232b0b370b27076406072703232b0b370b2707640b430))).map Grid.toRows)
private def box20987_7_gram23_run0 : Option (Grid 12) := box20987_7_gram23_run0Rows.map Grid.ofRows
private theorem box20987_7_gram23_run0_eq : (box20987_7_gram22_left.bind (run row20987Orientation.signs 21 0x73646072703232b0b370b2707640b1306072703232b0b370b27076406072703232b0b370b2707640b430)) = box20987_7_gram23_run0 := by decide +kernel

private theorem box20987_7_gram23_run : box20987_7_gram22_left.bind (run row20987Orientation.signs 21 0x73646072703232b0b370b2707640b1306072703232b0b370b27076406072703232b0b370b2707640b430) = box20987_7_gram23_run0 :=
  box20987_7_gram23_run0_eq

private def box20987_7_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_7_gram23_run0 0 0 0 7 (117071017318073) false).map Grid.toRows)
private def box20987_7_gram23_left : Option (Grid 12) := box20987_7_gram23_leftRows.map Grid.ofRows
private theorem box20987_7_gram23_left_eq : splitChild? row20987Orientation.signs box20987_7_gram23_run0 0 0 0 7 (117071017318073) false = box20987_7_gram23_left := by decide +kernel

private def box20987_7_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_7_gram23_run0 0 0 0 7 (117071017318073) true).map Grid.toRows)
private def box20987_7_gram23_right : Option (Grid 12) := box20987_7_gram23_rightRows.map Grid.ofRows
private theorem box20987_7_gram23_right_eq : splitChild? row20987Orientation.signs box20987_7_gram23_run0 0 0 0 7 (117071017318073) true = box20987_7_gram23_right := by decide +kernel

private def box20987_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_7_gram23_left.bind (run row20987Orientation.signs 32 0x938798a69875937593b4736487b3857397b196b194b1987187b086b0b6407640b3406340b140614093b897b591b5917580b3b5736072b53275325371b470b370b27032707640734071407130))).map Grid.toRows)
private def box20987_7_gram24_run0 : Option (Grid 12) := box20987_7_gram24_run0Rows.map Grid.ofRows
private theorem box20987_7_gram24_run0_eq : (box20987_7_gram23_left.bind (run row20987Orientation.signs 32 0x938798a69875937593b4736487b3857397b196b194b1987187b086b0b6407640b3406340b140614093b897b591b5917580b3b5736072b53275325371b470b370b27032707640734071407130)) = box20987_7_gram24_run0 := by decide +kernel

private def box20987_7_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_7_gram24_run0.bind (run row20987Orientation.signs 6 0x938798a69875937593b47364))).map Grid.toRows)
private def box20987_7_gram24_run32 : Option (Grid 12) := box20987_7_gram24_run32Rows.map Grid.ofRows
private theorem box20987_7_gram24_run32_eq : (box20987_7_gram24_run0.bind (run row20987Orientation.signs 6 0x938798a69875937593b47364)) = box20987_7_gram24_run32 := by decide +kernel

private theorem box20987_7_gram24_run : box20987_7_gram23_left.bind (run row20987Orientation.signs 38 0x938798a69875937593b4736487b3857397b196b194b1987187b086b0b6407640b3406340b140614093b897b591b5917580b3b5736072b53275325371b470b370b27032707640734071407130) = box20987_7_gram24_run32 :=
  run_from_eq row20987Orientation.signs 32 6 0x938798a69875937593b4736487b3857397b196b194b1987187b086b0b6407640b3406340b140614093b897b591b5917580b3b5736072b53275325371b470b370b27032707640734071407130 box20987_7_gram24_run0_eq (box20987_7_gram24_run32_eq)

def box20987_7_gram24 : Tree 12 := .close 38 0x938798a69875937593b4736487b3857397b196b194b1987187b086b0b6407640b3406340b140614093b897b591b5917580b3b5736072b53275325371b470b370b27032707640734071407130
private theorem box20987_7_gram24_checked : box20987_7_gram24.checkToFrom row20987Orientation.signs (fun _ => false) box20987_7_gram23_left = true :=
  Tree.checkToFrom_close_eq box20987_7_gram24_run (by decide +kernel)

private def box20987_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_7_gram23_right.bind (run row20987Orientation.signs 32 0x927597b375b392b3b593b283b273975392538253b38275325371825182b032b0b270b340714085b953b993b8b597937593b4736480b3b2732173b5327532703297b194b198718571537132b0b470b370b2707640b34063407140b130b32097b591b5917587b3b57380736072b53275327032537132b0b470b370b2707640714071307320))).map Grid.toRows)
private def box20987_7_gram25_run0 : Option (Grid 12) := box20987_7_gram25_run0Rows.map Grid.ofRows
private theorem box20987_7_gram25_run0_eq : (box20987_7_gram23_right.bind (run row20987Orientation.signs 32 0x927597b375b392b3b593b283b273975392538253b38275325371825182b032b0b270b340714085b953b993b8b597937593b4736480b3b2732173b5327532703297b194b198718571537132b0b470b370b2707640b34063407140b130b32097b591b5917587b3b57380736072b53275327032537132b0b470b370b2707640714071307320)) = box20987_7_gram25_run0 := by decide +kernel

private def box20987_7_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_7_gram25_run0.bind (run row20987Orientation.signs 32 0x927597b375b392b3b593b283b273975392538253b38275325371825182b032b0b270b340714085b953b993b8b597937593b4736480b3b2732173b5327532703297b194b1))).map Grid.toRows)
private def box20987_7_gram25_run32 : Option (Grid 12) := box20987_7_gram25_run32Rows.map Grid.ofRows
private theorem box20987_7_gram25_run32_eq : (box20987_7_gram25_run0.bind (run row20987Orientation.signs 32 0x927597b375b392b3b593b283b273975392538253b38275325371825182b032b0b270b340714085b953b993b8b597937593b4736480b3b2732173b5327532703297b194b1)) = box20987_7_gram25_run32 := by decide +kernel

private def box20987_7_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_7_gram25_run32.bind (run row20987Orientation.signs 2 0x927597b3))).map Grid.toRows)
private def box20987_7_gram25_run64 : Option (Grid 12) := box20987_7_gram25_run64Rows.map Grid.ofRows
private theorem box20987_7_gram25_run64_eq : (box20987_7_gram25_run32.bind (run row20987Orientation.signs 2 0x927597b3)) = box20987_7_gram25_run64 := by decide +kernel

private theorem box20987_7_gram25_run : box20987_7_gram23_right.bind (run row20987Orientation.signs 66 0x927597b375b392b3b593b283b273975392538253b38275325371825182b032b0b270b340714085b953b993b8b597937593b4736480b3b2732173b5327532703297b194b198718571537132b0b470b370b2707640b34063407140b130b32097b591b5917587b3b57380736072b53275327032537132b0b470b370b2707640714071307320) = box20987_7_gram25_run64 :=
  run_from_eq row20987Orientation.signs 32 34 0x927597b375b392b3b593b283b273975392538253b38275325371825182b032b0b270b340714085b953b993b8b597937593b4736480b3b2732173b5327532703297b194b198718571537132b0b470b370b2707640b34063407140b130b32097b591b5917587b3b57380736072b53275327032537132b0b470b370b2707640714071307320 box20987_7_gram25_run0_eq (run_from_eq row20987Orientation.signs 32 2 0x927597b375b392b3b593b283b273975392538253b38275325371825182b032b0b270b340714085b953b993b8b597937593b4736480b3b2732173b5327532703297b194b1 box20987_7_gram25_run32_eq (box20987_7_gram25_run64_eq))

def box20987_7_gram25 : Tree 12 := .close 66 0x927597b375b392b3b593b283b273975392538253b38275325371825182b032b0b270b340714085b953b993b8b597937593b4736480b3b2732173b5327532703297b194b198718571537132b0b470b370b2707640b34063407140b130b32097b591b5917587b3b57380736072b53275327032537132b0b470b370b2707640714071307320
private theorem box20987_7_gram25_checked : box20987_7_gram25.checkToFrom row20987Orientation.signs (fun _ => false) box20987_7_gram23_right = true :=
  Tree.checkToFrom_close_eq box20987_7_gram25_run (by decide +kernel)

def box20987_7_gram23 : Tree 12 := .split 21 0x73646072703232b0b370b2707640b1306072703232b0b370b27076406072703232b0b370b2707640b430 0 7 (117071017318073) box20987_7_gram24 box20987_7_gram25
private theorem box20987_7_gram23_checked : box20987_7_gram23.checkToFrom row20987Orientation.signs (fun _ => false) box20987_7_gram22_left = true :=
  Tree.checkToFrom_split_eq box20987_7_gram23_run box20987_7_gram23_left_eq box20987_7_gram23_right_eq box20987_7_gram24_checked box20987_7_gram25_checked

private def box20987_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_7_gram22_right.bind (run row20987Orientation.signs 11 0x7364b6707640607276406072703232b0b370b2707640))).map Grid.toRows)
private def box20987_7_gram26_run0 : Option (Grid 12) := box20987_7_gram26_run0Rows.map Grid.ofRows
private theorem box20987_7_gram26_run0_eq : (box20987_7_gram22_right.bind (run row20987Orientation.signs 11 0x7364b6707640607276406072703232b0b370b2707640)) = box20987_7_gram26_run0 := by decide +kernel

private theorem box20987_7_gram26_run : box20987_7_gram22_right.bind (run row20987Orientation.signs 11 0x7364b6707640607276406072703232b0b370b2707640) = box20987_7_gram26_run0 :=
  box20987_7_gram26_run0_eq

private def box20987_7_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_7_gram26_run0 0 0 0 7 (117186949011345) false).map Grid.toRows)
private def box20987_7_gram26_left : Option (Grid 12) := box20987_7_gram26_leftRows.map Grid.ofRows
private theorem box20987_7_gram26_left_eq : splitChild? row20987Orientation.signs box20987_7_gram26_run0 0 0 0 7 (117186949011345) false = box20987_7_gram26_left := by decide +kernel

private def box20987_7_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_7_gram26_run0 0 0 0 7 (117186949011345) true).map Grid.toRows)
private def box20987_7_gram26_right : Option (Grid 12) := box20987_7_gram26_rightRows.map Grid.ofRows
private theorem box20987_7_gram26_right_eq : splitChild? row20987Orientation.signs box20987_7_gram26_run0 0 0 0 7 (117186949011345) true = box20987_7_gram26_right := by decide +kernel

private def box20987_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_7_gram26_left.bind (run row20987Orientation.signs 24 0x53b993b8937593b494b19871b13097b591b5917587b3b573b5327532537132b0b470b370b270b46073407140b1307130))).map Grid.toRows)
private def box20987_7_gram27_run0 : Option (Grid 12) := box20987_7_gram27_run0Rows.map Grid.ofRows
private theorem box20987_7_gram27_run0_eq : (box20987_7_gram26_left.bind (run row20987Orientation.signs 24 0x53b993b8937593b494b19871b13097b591b5917587b3b573b5327532537132b0b470b370b270b46073407140b1307130)) = box20987_7_gram27_run0 := by decide +kernel

private theorem box20987_7_gram27_run : box20987_7_gram26_left.bind (run row20987Orientation.signs 24 0x53b993b8937593b494b19871b13097b591b5917587b3b573b5327532537132b0b470b370b270b46073407140b1307130) = box20987_7_gram27_run0 :=
  box20987_7_gram27_run0_eq

def box20987_7_gram27 : Tree 12 := .close 24 0x53b993b8937593b494b19871b13097b591b5917587b3b573b5327532537132b0b470b370b270b46073407140b1307130
private theorem box20987_7_gram27_checked : box20987_7_gram27.checkToFrom row20987Orientation.signs (fun _ => false) box20987_7_gram26_left = true :=
  Tree.checkToFrom_close_eq box20987_7_gram27_run (by decide +kernel)

private def box20987_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_7_gram26_right.bind (run row20987Orientation.signs 27 0x53b993b8937593b497b194b198715371b4707140b13097b591b5917587b3b573b5327532703232b0b370b270b4607140b13071307320))).map Grid.toRows)
private def box20987_7_gram28_run0 : Option (Grid 12) := box20987_7_gram28_run0Rows.map Grid.ofRows
private theorem box20987_7_gram28_run0_eq : (box20987_7_gram26_right.bind (run row20987Orientation.signs 27 0x53b993b8937593b497b194b198715371b4707140b13097b591b5917587b3b573b5327532703232b0b370b270b4607140b13071307320)) = box20987_7_gram28_run0 := by decide +kernel

private theorem box20987_7_gram28_run : box20987_7_gram26_right.bind (run row20987Orientation.signs 27 0x53b993b8937593b497b194b198715371b4707140b13097b591b5917587b3b573b5327532703232b0b370b270b4607140b13071307320) = box20987_7_gram28_run0 :=
  box20987_7_gram28_run0_eq

def box20987_7_gram28 : Tree 12 := .close 27 0x53b993b8937593b497b194b198715371b4707140b13097b591b5917587b3b573b5327532703232b0b370b270b4607140b13071307320
private theorem box20987_7_gram28_checked : box20987_7_gram28.checkToFrom row20987Orientation.signs (fun _ => false) box20987_7_gram26_right = true :=
  Tree.checkToFrom_close_eq box20987_7_gram28_run (by decide +kernel)

def box20987_7_gram26 : Tree 12 := .split 11 0x7364b6707640607276406072703232b0b370b2707640 0 7 (117186949011345) box20987_7_gram27 box20987_7_gram28
private theorem box20987_7_gram26_checked : box20987_7_gram26.checkToFrom row20987Orientation.signs (fun _ => false) box20987_7_gram22_right = true :=
  Tree.checkToFrom_split_eq box20987_7_gram26_run box20987_7_gram26_left_eq box20987_7_gram26_right_eq box20987_7_gram27_checked box20987_7_gram28_checked

def box20987_7_gram22 : Tree 12 := .split 0 0x0 0 11 (80089157003843) box20987_7_gram23 box20987_7_gram26
private theorem box20987_7_gram22_checked : box20987_7_gram22.checkToFrom row20987Orientation.signs (fun _ => false) box20987_7_gram20_right = true :=
  Tree.checkToFrom_split_eq box20987_7_gram22_run box20987_7_gram22_left_eq box20987_7_gram22_right_eq box20987_7_gram23_checked box20987_7_gram26_checked

def box20987_7_gram20 : Tree 12 := .split 2 0xb672b270 0 7 (105129561647180) box20987_7_gram21 box20987_7_gram22
private theorem box20987_7_gram20_checked : box20987_7_gram20.checkToFrom row20987Orientation.signs (fun _ => false) box20987_7_gram19_left = true :=
  Tree.checkToFrom_split_eq box20987_7_gram20_run box20987_7_gram20_left_eq box20987_7_gram20_right_eq box20987_7_gram21_checked box20987_7_gram22_checked

private theorem box20987_7_gram29_run : box20987_7_gram19_right.bind (run row20987Orientation.signs 0 0x0) = box20987_7_gram19_right :=
  run_from_zero row20987Orientation.signs 0 box20987_7_gram19_right

private def box20987_7_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_7_gram19_right 0 0 0 7 (105129561647180) false).map Grid.toRows)
private def box20987_7_gram29_left : Option (Grid 12) := box20987_7_gram29_leftRows.map Grid.ofRows
private theorem box20987_7_gram29_left_eq : splitChild? row20987Orientation.signs box20987_7_gram19_right 0 0 0 7 (105129561647180) false = box20987_7_gram29_left := by decide +kernel

private def box20987_7_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_7_gram19_right 0 0 0 7 (105129561647180) true).map Grid.toRows)
private def box20987_7_gram29_right : Option (Grid 12) := box20987_7_gram29_rightRows.map Grid.ofRows
private theorem box20987_7_gram29_right_eq : splitChild? row20987Orientation.signs box20987_7_gram19_right 0 0 0 7 (105129561647180) true = box20987_7_gram29_right := by decide +kernel

private def box20987_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_7_gram29_left.bind (run row20987Orientation.signs 32 0x84a6a485a58486738573845387b084b085a6a48684b5b574657486738573807384636543637287b186715371b47054707640b5406340b1407140321085b92175b57473547154705460525341504187b06570b470547076407540b430b13054106574507480736052547175416570b3707640734071407130))).map Grid.toRows)
private def box20987_7_gram30_run0 : Option (Grid 12) := box20987_7_gram30_run0Rows.map Grid.ofRows
private theorem box20987_7_gram30_run0_eq : (box20987_7_gram29_left.bind (run row20987Orientation.signs 32 0x84a6a485a58486738573845387b084b085a6a48684b5b574657486738573807384636543637287b186715371b47054707640b5406340b1407140321085b92175b57473547154705460525341504187b06570b470547076407540b430b13054106574507480736052547175416570b3707640734071407130)) = box20987_7_gram30_run0 := by decide +kernel

private def box20987_7_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_7_gram30_run0.bind (run row20987Orientation.signs 28 0x84a6a485a58486738573845387b084b085a6a48684b5b574657486738573807384636543637287b186715371b47054707640b5406340b140))).map Grid.toRows)
private def box20987_7_gram30_run32 : Option (Grid 12) := box20987_7_gram30_run32Rows.map Grid.ofRows
private theorem box20987_7_gram30_run32_eq : (box20987_7_gram30_run0.bind (run row20987Orientation.signs 28 0x84a6a485a58486738573845387b084b085a6a48684b5b574657486738573807384636543637287b186715371b47054707640b5406340b140)) = box20987_7_gram30_run32 := by decide +kernel

private theorem box20987_7_gram30_run : box20987_7_gram29_left.bind (run row20987Orientation.signs 60 0x84a6a485a58486738573845387b084b085a6a48684b5b574657486738573807384636543637287b186715371b47054707640b5406340b1407140321085b92175b57473547154705460525341504187b06570b470547076407540b430b13054106574507480736052547175416570b3707640734071407130) = box20987_7_gram30_run32 :=
  run_from_eq row20987Orientation.signs 32 28 0x84a6a485a58486738573845387b084b085a6a48684b5b574657486738573807384636543637287b186715371b47054707640b5406340b1407140321085b92175b57473547154705460525341504187b06570b470547076407540b430b13054106574507480736052547175416570b3707640734071407130 box20987_7_gram30_run0_eq (box20987_7_gram30_run32_eq)

def box20987_7_gram30 : Tree 12 := .close 60 0x84a6a485a58486738573845387b084b085a6a48684b5b574657486738573807384636543637287b186715371b47054707640b5406340b1407140321085b92175b57473547154705460525341504187b06570b470547076407540b430b13054106574507480736052547175416570b3707640734071407130
private theorem box20987_7_gram30_checked : box20987_7_gram30.checkToFrom row20987Orientation.signs (fun _ => false) box20987_7_gram29_left = true :=
  Tree.checkToFrom_close_eq box20987_7_gram30_run (by decide +kernel)

private theorem box20987_7_gram31_run : box20987_7_gram29_right.bind (run row20987Orientation.signs 0 0x0) = box20987_7_gram29_right :=
  run_from_zero row20987Orientation.signs 0 box20987_7_gram29_right

private def box20987_7_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_7_gram29_right 0 0 0 11 (116276075115309) false).map Grid.toRows)
private def box20987_7_gram31_left : Option (Grid 12) := box20987_7_gram31_leftRows.map Grid.ofRows
private theorem box20987_7_gram31_left_eq : splitChild? row20987Orientation.signs box20987_7_gram29_right 0 0 0 11 (116276075115309) false = box20987_7_gram31_left := by decide +kernel

private def box20987_7_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_7_gram29_right 0 0 0 11 (116276075115309) true).map Grid.toRows)
private def box20987_7_gram31_right : Option (Grid 12) := box20987_7_gram31_rightRows.map Grid.ofRows
private theorem box20987_7_gram31_right_eq : splitChild? row20987Orientation.signs box20987_7_gram29_right 0 0 0 11 (116276075115309) true = box20987_7_gram31_right := by decide +kernel

private def box20987_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_7_gram31_left.bind (run row20987Orientation.signs 22 0x60727532703232b0b370b2707364764063406072703232b0b2707640b430b3206072703232b0b370b2707640))).map Grid.toRows)
private def box20987_7_gram32_run0 : Option (Grid 12) := box20987_7_gram32_run0Rows.map Grid.ofRows
private theorem box20987_7_gram32_run0_eq : (box20987_7_gram31_left.bind (run row20987Orientation.signs 22 0x60727532703232b0b370b2707364764063406072703232b0b2707640b430b3206072703232b0b370b2707640)) = box20987_7_gram32_run0 := by decide +kernel

private theorem box20987_7_gram32_run : box20987_7_gram31_left.bind (run row20987Orientation.signs 22 0x60727532703232b0b370b2707364764063406072703232b0b2707640b430b3206072703232b0b370b2707640) = box20987_7_gram32_run0 :=
  box20987_7_gram32_run0_eq

private def box20987_7_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_7_gram32_run0 0 0 0 7 (117428423255665) false).map Grid.toRows)
private def box20987_7_gram32_left : Option (Grid 12) := box20987_7_gram32_leftRows.map Grid.ofRows
private theorem box20987_7_gram32_left_eq : splitChild? row20987Orientation.signs box20987_7_gram32_run0 0 0 0 7 (117428423255665) false = box20987_7_gram32_left := by decide +kernel

private def box20987_7_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_7_gram32_run0 0 0 0 7 (117428423255665) true).map Grid.toRows)
private def box20987_7_gram32_right : Option (Grid 12) := box20987_7_gram32_rightRows.map Grid.ofRows
private theorem box20987_7_gram32_right_eq : splitChild? row20987Orientation.signs box20987_7_gram32_run0 0 0 0 7 (117428423255665) true = box20987_7_gram32_right := by decide +kernel

private def box20987_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_7_gram32_left.bind (run row20987Orientation.signs 32 0xb1a6a186ba95a1959175a584b5738573ba6397538453a14363727532b6815471537187b084b03270b54085b993b893b7a486a38691b57364b5738173807350738463864398b263727532537187b084b082b0b6407640b540b3406340b14061409275736480b3807350736072753254715371b670b470b370b27032707640734063407140b1307130))).map Grid.toRows)
private def box20987_7_gram33_run0 : Option (Grid 12) := box20987_7_gram33_run0Rows.map Grid.ofRows
private theorem box20987_7_gram33_run0_eq : (box20987_7_gram32_left.bind (run row20987Orientation.signs 32 0xb1a6a186ba95a1959175a584b5738573ba6397538453a14363727532b6815471537187b084b03270b54085b993b893b7a486a38691b57364b5738173807350738463864398b263727532537187b084b082b0b6407640b540b3406340b14061409275736480b3807350736072753254715371b670b470b370b27032707640734063407140b1307130)) = box20987_7_gram33_run0 := by decide +kernel

private def box20987_7_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_7_gram33_run0.bind (run row20987Orientation.signs 32 0xb1a6a186ba95a1959175a584b5738573ba6397538453a14363727532b6815471537187b084b03270b54085b993b893b7a486a38691b57364b5738173807350738463864398b26372))).map Grid.toRows)
private def box20987_7_gram33_run32 : Option (Grid 12) := box20987_7_gram33_run32Rows.map Grid.ofRows
private theorem box20987_7_gram33_run32_eq : (box20987_7_gram33_run0.bind (run row20987Orientation.signs 32 0xb1a6a186ba95a1959175a584b5738573ba6397538453a14363727532b6815471537187b084b03270b54085b993b893b7a486a38691b57364b5738173807350738463864398b26372)) = box20987_7_gram33_run32 := by decide +kernel

private def box20987_7_gram33_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_7_gram33_run32.bind (run row20987Orientation.signs 4 0xb1a6a186ba95a195))).map Grid.toRows)
private def box20987_7_gram33_run64 : Option (Grid 12) := box20987_7_gram33_run64Rows.map Grid.ofRows
private theorem box20987_7_gram33_run64_eq : (box20987_7_gram33_run32.bind (run row20987Orientation.signs 4 0xb1a6a186ba95a195)) = box20987_7_gram33_run64 := by decide +kernel

private theorem box20987_7_gram33_run : box20987_7_gram32_left.bind (run row20987Orientation.signs 68 0xb1a6a186ba95a1959175a584b5738573ba6397538453a14363727532b6815471537187b084b03270b54085b993b893b7a486a38691b57364b5738173807350738463864398b263727532537187b084b082b0b6407640b540b3406340b14061409275736480b3807350736072753254715371b670b470b370b27032707640734063407140b1307130) = box20987_7_gram33_run64 :=
  run_from_eq row20987Orientation.signs 32 36 0xb1a6a186ba95a1959175a584b5738573ba6397538453a14363727532b6815471537187b084b03270b54085b993b893b7a486a38691b57364b5738173807350738463864398b263727532537187b084b082b0b6407640b540b3406340b14061409275736480b3807350736072753254715371b670b470b370b27032707640734063407140b1307130 box20987_7_gram33_run0_eq (run_from_eq row20987Orientation.signs 32 4 0xb1a6a186ba95a1959175a584b5738573ba6397538453a14363727532b6815471537187b084b03270b54085b993b893b7a486a38691b57364b5738173807350738463864398b26372 box20987_7_gram33_run32_eq (box20987_7_gram33_run64_eq))

def box20987_7_gram33 : Tree 12 := .close 68 0xb1a6a186ba95a1959175a584b5738573ba6397538453a14363727532b6815471537187b084b03270b54085b993b893b7a486a38691b57364b5738173807350738463864398b263727532537187b084b082b0b6407640b540b3406340b14061409275736480b3807350736072753254715371b670b470b370b27032707640734063407140b1307130
private theorem box20987_7_gram33_checked : box20987_7_gram33.checkToFrom row20987Orientation.signs (fun _ => false) box20987_7_gram32_left = true :=
  Tree.checkToFrom_close_eq box20987_7_gram33_run (by decide +kernel)

private def box20987_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_7_gram32_right.bind (run row20987Orientation.signs 32 0xb2838253b340321085b9b57385732173b5329871537187b082b032b0b470b370b2707140b4302130b320321097b591b5917580b3b573827321738073b53275327032537132b0b370b2707140b130713021307320))).map Grid.toRows)
private def box20987_7_gram34_run0 : Option (Grid 12) := box20987_7_gram34_run0Rows.map Grid.ofRows
private theorem box20987_7_gram34_run0_eq : (box20987_7_gram32_right.bind (run row20987Orientation.signs 32 0xb2838253b340321085b9b57385732173b5329871537187b082b032b0b470b370b2707140b4302130b320321097b591b5917580b3b573827321738073b53275327032537132b0b370b2707140b130713021307320)) = box20987_7_gram34_run0 := by decide +kernel

private def box20987_7_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_7_gram34_run0.bind (run row20987Orientation.signs 10 0xb2838253b340321085b9b57385732173b5329871))).map Grid.toRows)
private def box20987_7_gram34_run32 : Option (Grid 12) := box20987_7_gram34_run32Rows.map Grid.ofRows
private theorem box20987_7_gram34_run32_eq : (box20987_7_gram34_run0.bind (run row20987Orientation.signs 10 0xb2838253b340321085b9b57385732173b5329871)) = box20987_7_gram34_run32 := by decide +kernel

private theorem box20987_7_gram34_run : box20987_7_gram32_right.bind (run row20987Orientation.signs 42 0xb2838253b340321085b9b57385732173b5329871537187b082b032b0b470b370b2707140b4302130b320321097b591b5917580b3b573827321738073b53275327032537132b0b370b2707140b130713021307320) = box20987_7_gram34_run32 :=
  run_from_eq row20987Orientation.signs 32 10 0xb2838253b340321085b9b57385732173b5329871537187b082b032b0b470b370b2707140b4302130b320321097b591b5917580b3b573827321738073b53275327032537132b0b370b2707140b130713021307320 box20987_7_gram34_run0_eq (box20987_7_gram34_run32_eq)

def box20987_7_gram34 : Tree 12 := .close 42 0xb2838253b340321085b9b57385732173b5329871537187b082b032b0b470b370b2707140b4302130b320321097b591b5917580b3b573827321738073b53275327032537132b0b370b2707140b130713021307320
private theorem box20987_7_gram34_checked : box20987_7_gram34.checkToFrom row20987Orientation.signs (fun _ => false) box20987_7_gram32_right = true :=
  Tree.checkToFrom_close_eq box20987_7_gram34_run (by decide +kernel)

def box20987_7_gram32 : Tree 12 := .split 22 0x60727532703232b0b370b2707364764063406072703232b0b2707640b430b3206072703232b0b370b2707640 0 7 (117428423255665) box20987_7_gram33 box20987_7_gram34
private theorem box20987_7_gram32_checked : box20987_7_gram32.checkToFrom row20987Orientation.signs (fun _ => false) box20987_7_gram31_left = true :=
  Tree.checkToFrom_split_eq box20987_7_gram32_run box20987_7_gram32_left_eq box20987_7_gram32_right_eq box20987_7_gram33_checked box20987_7_gram34_checked

private def box20987_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_7_gram31_right.bind (run row20987Orientation.signs 11 0x703232b0b430b130b32073646072b370b270764087b0))).map Grid.toRows)
private def box20987_7_gram35_run0 : Option (Grid 12) := box20987_7_gram35_run0Rows.map Grid.ofRows
private theorem box20987_7_gram35_run0_eq : (box20987_7_gram31_right.bind (run row20987Orientation.signs 11 0x703232b0b430b130b32073646072b370b270764087b0)) = box20987_7_gram35_run0 := by decide +kernel

private theorem box20987_7_gram35_run : box20987_7_gram31_right.bind (run row20987Orientation.signs 11 0x703232b0b430b130b32073646072b370b270764087b0) = box20987_7_gram35_run0 :=
  box20987_7_gram35_run0_eq

private def box20987_7_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_7_gram35_run0 0 0 0 7 (117703609941450) false).map Grid.toRows)
private def box20987_7_gram35_left : Option (Grid 12) := box20987_7_gram35_leftRows.map Grid.ofRows
private theorem box20987_7_gram35_left_eq : splitChild? row20987Orientation.signs box20987_7_gram35_run0 0 0 0 7 (117703609941450) false = box20987_7_gram35_left := by decide +kernel

private def box20987_7_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_7_gram35_run0 0 0 0 7 (117703609941450) true).map Grid.toRows)
private def box20987_7_gram35_right : Option (Grid 12) := box20987_7_gram35_rightRows.map Grid.ofRows
private theorem box20987_7_gram35_right_eq : splitChild? row20987Orientation.signs box20987_7_gram35_run0 0 0 0 7 (117703609941450) true = box20987_7_gram35_right := by decide +kernel

private def box20987_7_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_7_gram35_left.bind (run row20987Orientation.signs 32 0x81a686a5a1959175a584657485736573817397538753845375325471537187b084b085b993b893b7b387a48691b5736484638643804398b2b57187b084b082b07640b540b3406340b1406140927580b3807350736072753254715371b470b370b27032707640734071407130))).map Grid.toRows)
private def box20987_7_gram36_run0 : Option (Grid 12) := box20987_7_gram36_run0Rows.map Grid.ofRows
private theorem box20987_7_gram36_run0_eq : (box20987_7_gram35_left.bind (run row20987Orientation.signs 32 0x81a686a5a1959175a584657485736573817397538753845375325471537187b084b085b993b893b7b387a48691b5736484638643804398b2b57187b084b082b07640b540b3406340b1406140927580b3807350736072753254715371b470b370b27032707640734071407130)) = box20987_7_gram36_run0 := by decide +kernel

private def box20987_7_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_7_gram36_run0.bind (run row20987Orientation.signs 22 0x81a686a5a1959175a584657485736573817397538753845375325471537187b084b085b993b893b7b387a486))).map Grid.toRows)
private def box20987_7_gram36_run32 : Option (Grid 12) := box20987_7_gram36_run32Rows.map Grid.ofRows
private theorem box20987_7_gram36_run32_eq : (box20987_7_gram36_run0.bind (run row20987Orientation.signs 22 0x81a686a5a1959175a584657485736573817397538753845375325471537187b084b085b993b893b7b387a486)) = box20987_7_gram36_run32 := by decide +kernel

private theorem box20987_7_gram36_run : box20987_7_gram35_left.bind (run row20987Orientation.signs 54 0x81a686a5a1959175a584657485736573817397538753845375325471537187b084b085b993b893b7b387a48691b5736484638643804398b2b57187b084b082b07640b540b3406340b1406140927580b3807350736072753254715371b470b370b27032707640734071407130) = box20987_7_gram36_run32 :=
  run_from_eq row20987Orientation.signs 32 22 0x81a686a5a1959175a584657485736573817397538753845375325471537187b084b085b993b893b7b387a48691b5736484638643804398b2b57187b084b082b07640b540b3406340b1406140927580b3807350736072753254715371b470b370b27032707640734071407130 box20987_7_gram36_run0_eq (box20987_7_gram36_run32_eq)

def box20987_7_gram36 : Tree 12 := .close 54 0x81a686a5a1959175a584657485736573817397538753845375325471537187b084b085b993b893b7b387a48691b5736484638643804398b2b57187b084b082b07640b540b3406340b1406140927580b3807350736072753254715371b470b370b27032707640734071407130
private theorem box20987_7_gram36_checked : box20987_7_gram36.checkToFrom row20987Orientation.signs (fun _ => false) box20987_7_gram35_left = true :=
  Tree.checkToFrom_close_eq box20987_7_gram36_run (by decide +kernel)

private def box20987_7_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_7_gram35_right.bind (run row20987Orientation.signs 32 0xb283b2738253b382538253718251b370b270321085b973648573827381732173b5327532703287b19871b57187b076406340b1302130b320321097b591b591758173217380736072b532753287b1b5715371b370b27076407140b1302130b32081736072703287b1b370b27032707640714071307320))).map Grid.toRows)
private def box20987_7_gram37_run0 : Option (Grid 12) := box20987_7_gram37_run0Rows.map Grid.ofRows
private theorem box20987_7_gram37_run0_eq : (box20987_7_gram35_right.bind (run row20987Orientation.signs 32 0xb283b2738253b382538253718251b370b270321085b973648573827381732173b5327532703287b19871b57187b076406340b1302130b320321097b591b591758173217380736072b532753287b1b5715371b370b27076407140b1302130b32081736072703287b1b370b27032707640714071307320)) = box20987_7_gram37_run0 := by decide +kernel

private def box20987_7_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_7_gram37_run0.bind (run row20987Orientation.signs 27 0xb283b2738253b382538253718251b370b270321085b973648573827381732173b5327532703287b19871b57187b076406340b1302130))).map Grid.toRows)
private def box20987_7_gram37_run32 : Option (Grid 12) := box20987_7_gram37_run32Rows.map Grid.ofRows
private theorem box20987_7_gram37_run32_eq : (box20987_7_gram37_run0.bind (run row20987Orientation.signs 27 0xb283b2738253b382538253718251b370b270321085b973648573827381732173b5327532703287b19871b57187b076406340b1302130)) = box20987_7_gram37_run32 := by decide +kernel

private theorem box20987_7_gram37_run : box20987_7_gram35_right.bind (run row20987Orientation.signs 59 0xb283b2738253b382538253718251b370b270321085b973648573827381732173b5327532703287b19871b57187b076406340b1302130b320321097b591b591758173217380736072b532753287b1b5715371b370b27076407140b1302130b32081736072703287b1b370b27032707640714071307320) = box20987_7_gram37_run32 :=
  run_from_eq row20987Orientation.signs 32 27 0xb283b2738253b382538253718251b370b270321085b973648573827381732173b5327532703287b19871b57187b076406340b1302130b320321097b591b591758173217380736072b532753287b1b5715371b370b27076407140b1302130b32081736072703287b1b370b27032707640714071307320 box20987_7_gram37_run0_eq (box20987_7_gram37_run32_eq)

def box20987_7_gram37 : Tree 12 := .close 59 0xb283b2738253b382538253718251b370b270321085b973648573827381732173b5327532703287b19871b57187b076406340b1302130b320321097b591b591758173217380736072b532753287b1b5715371b370b27076407140b1302130b32081736072703287b1b370b27032707640714071307320
private theorem box20987_7_gram37_checked : box20987_7_gram37.checkToFrom row20987Orientation.signs (fun _ => false) box20987_7_gram35_right = true :=
  Tree.checkToFrom_close_eq box20987_7_gram37_run (by decide +kernel)

def box20987_7_gram35 : Tree 12 := .split 11 0x703232b0b430b130b32073646072b370b270764087b0 0 7 (117703609941450) box20987_7_gram36 box20987_7_gram37
private theorem box20987_7_gram35_checked : box20987_7_gram35.checkToFrom row20987Orientation.signs (fun _ => false) box20987_7_gram31_right = true :=
  Tree.checkToFrom_split_eq box20987_7_gram35_run box20987_7_gram35_left_eq box20987_7_gram35_right_eq box20987_7_gram36_checked box20987_7_gram37_checked

def box20987_7_gram31 : Tree 12 := .split 0 0x0 0 11 (116276075115309) box20987_7_gram32 box20987_7_gram35
private theorem box20987_7_gram31_checked : box20987_7_gram31.checkToFrom row20987Orientation.signs (fun _ => false) box20987_7_gram29_right = true :=
  Tree.checkToFrom_split_eq box20987_7_gram31_run box20987_7_gram31_left_eq box20987_7_gram31_right_eq box20987_7_gram32_checked box20987_7_gram35_checked

def box20987_7_gram29 : Tree 12 := .split 0 0x0 0 7 (105129561647180) box20987_7_gram30 box20987_7_gram31
private theorem box20987_7_gram29_checked : box20987_7_gram29.checkToFrom row20987Orientation.signs (fun _ => false) box20987_7_gram19_right = true :=
  Tree.checkToFrom_split_eq box20987_7_gram29_run box20987_7_gram29_left_eq box20987_7_gram29_right_eq box20987_7_gram30_checked box20987_7_gram31_checked

def box20987_7_gram19 : Tree 12 := .split 0 0x0 0 11 (98182616059576) box20987_7_gram20 box20987_7_gram29
private theorem box20987_7_gram19_checked : box20987_7_gram19.checkToFrom row20987Orientation.signs (fun _ => false) box20987_7_gram17_right = true :=
  Tree.checkToFrom_split_eq box20987_7_gram19_run box20987_7_gram19_left_eq box20987_7_gram19_right_eq box20987_7_gram20_checked box20987_7_gram29_checked

def box20987_7_gram17 : Tree 12 := .split 0 0x0 0 7 (78598446219457) box20987_7_gram18 box20987_7_gram19
theorem box20987_7_gram17_checked : box20987_7_gram17.checkToFrom row20987Orientation.signs (fun _ => false) box20987_7_gram16_left = true :=
  Tree.checkToFrom_split_eq box20987_7_gram17_run box20987_7_gram17_left_eq box20987_7_gram17_right_eq box20987_7_gram18_checked box20987_7_gram19_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
