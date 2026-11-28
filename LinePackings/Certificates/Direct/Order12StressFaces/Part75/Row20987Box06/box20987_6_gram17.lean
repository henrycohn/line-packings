module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box06.Bounds

/-! # Gram checks for row 20987 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box20987_6_gram17_run : box20987_6_gram16_left.bind (run row20987Orientation.signs 0 0x0) = box20987_6_gram16_left :=
  run_from_zero row20987Orientation.signs 0 box20987_6_gram16_left

private def box20987_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_6_gram16_left 0 0 0 7 (79481859569847) false).map Grid.toRows)
private def box20987_6_gram17_left : Option (Grid 12) := box20987_6_gram17_leftRows.map Grid.ofRows
private theorem box20987_6_gram17_left_eq : splitChild? row20987Orientation.signs box20987_6_gram16_left 0 0 0 7 (79481859569847) false = box20987_6_gram17_left := by decide +kernel

private def box20987_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_6_gram16_left 0 0 0 7 (79481859569847) true).map Grid.toRows)
private def box20987_6_gram17_right : Option (Grid 12) := box20987_6_gram17_rightRows.map Grid.ofRows
private theorem box20987_6_gram17_right_eq : splitChild? row20987Orientation.signs box20987_6_gram16_left 0 0 0 7 (79481859569847) true = box20987_6_gram17_right := by decide +kernel

private def box20987_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_6_gram17_left.bind (run row20987Orientation.signs 3 0x754171407130))).map Grid.toRows)
private def box20987_6_gram18_run0 : Option (Grid 12) := box20987_6_gram18_run0Rows.map Grid.ofRows
private theorem box20987_6_gram18_run0_eq : (box20987_6_gram17_left.bind (run row20987Orientation.signs 3 0x754171407130)) = box20987_6_gram18_run0 := by decide +kernel

private theorem box20987_6_gram18_run : box20987_6_gram17_left.bind (run row20987Orientation.signs 3 0x754171407130) = box20987_6_gram18_run0 :=
  box20987_6_gram18_run0_eq

def box20987_6_gram18 : Tree 12 := .close 3 0x754171407130
private theorem box20987_6_gram18_checked : box20987_6_gram18.checkToFrom row20987Orientation.signs (fun _ => false) box20987_6_gram17_left = true :=
  Tree.checkToFrom_close_eq box20987_6_gram18_run (by decide +kernel)

private def box20987_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_6_gram17_right.bind (run row20987Orientation.signs 1 0x7640))).map Grid.toRows)
private def box20987_6_gram19_run0 : Option (Grid 12) := box20987_6_gram19_run0Rows.map Grid.ofRows
private theorem box20987_6_gram19_run0_eq : (box20987_6_gram17_right.bind (run row20987Orientation.signs 1 0x7640)) = box20987_6_gram19_run0 := by decide +kernel

private theorem box20987_6_gram19_run : box20987_6_gram17_right.bind (run row20987Orientation.signs 1 0x7640) = box20987_6_gram19_run0 :=
  box20987_6_gram19_run0_eq

private def box20987_6_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_6_gram19_run0 0 0 0 11 (97399690106183) false).map Grid.toRows)
private def box20987_6_gram19_left : Option (Grid 12) := box20987_6_gram19_leftRows.map Grid.ofRows
private theorem box20987_6_gram19_left_eq : splitChild? row20987Orientation.signs box20987_6_gram19_run0 0 0 0 11 (97399690106183) false = box20987_6_gram19_left := by decide +kernel

private def box20987_6_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_6_gram19_run0 0 0 0 11 (97399690106183) true).map Grid.toRows)
private def box20987_6_gram19_right : Option (Grid 12) := box20987_6_gram19_rightRows.map Grid.ofRows
private theorem box20987_6_gram19_right_eq : splitChild? row20987Orientation.signs box20987_6_gram19_run0 0 0 0 11 (97399690106183) true = box20987_6_gram19_right := by decide +kernel

private def box20987_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_6_gram19_left.bind (run row20987Orientation.signs 1 0xb672))).map Grid.toRows)
private def box20987_6_gram20_run0 : Option (Grid 12) := box20987_6_gram20_run0Rows.map Grid.ofRows
private theorem box20987_6_gram20_run0_eq : (box20987_6_gram19_left.bind (run row20987Orientation.signs 1 0xb672)) = box20987_6_gram20_run0 := by decide +kernel

private theorem box20987_6_gram20_run : box20987_6_gram19_left.bind (run row20987Orientation.signs 1 0xb672) = box20987_6_gram20_run0 :=
  box20987_6_gram20_run0_eq

private def box20987_6_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_6_gram20_run0 0 0 0 7 (105787826296273) false).map Grid.toRows)
private def box20987_6_gram20_left : Option (Grid 12) := box20987_6_gram20_leftRows.map Grid.ofRows
private theorem box20987_6_gram20_left_eq : splitChild? row20987Orientation.signs box20987_6_gram20_run0 0 0 0 7 (105787826296273) false = box20987_6_gram20_left := by decide +kernel

private def box20987_6_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_6_gram20_run0 0 0 0 7 (105787826296273) true).map Grid.toRows)
private def box20987_6_gram20_right : Option (Grid 12) := box20987_6_gram20_rightRows.map Grid.ofRows
private theorem box20987_6_gram20_right_eq : splitChild? row20987Orientation.signs box20987_6_gram20_run0 0 0 0 7 (105787826296273) true = box20987_6_gram20_right := by decide +kernel

private def box20987_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_6_gram20_left.bind (run row20987Orientation.signs 32 0x98a6987596758673857386436543637298719671537187b084b06340714085b997b591b5b57465747354715480b38073b4705470b3707640b540b340705460526570b47054707540b430b130541065745074547153717541b3707640734071407130))).map Grid.toRows)
private def box20987_6_gram21_run0 : Option (Grid 12) := box20987_6_gram21_run0Rows.map Grid.ofRows
private theorem box20987_6_gram21_run0_eq : (box20987_6_gram20_left.bind (run row20987Orientation.signs 32 0x98a6987596758673857386436543637298719671537187b084b06340714085b997b591b5b57465747354715480b38073b4705470b3707640b540b340705460526570b47054707540b430b130541065745074547153717541b3707640734071407130)) = box20987_6_gram21_run0 := by decide +kernel

private def box20987_6_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_6_gram21_run0.bind (run row20987Orientation.signs 17 0x98a6987596758673857386436543637298719671537187b084b06340714085b997b5))).map Grid.toRows)
private def box20987_6_gram21_run32 : Option (Grid 12) := box20987_6_gram21_run32Rows.map Grid.ofRows
private theorem box20987_6_gram21_run32_eq : (box20987_6_gram21_run0.bind (run row20987Orientation.signs 17 0x98a6987596758673857386436543637298719671537187b084b06340714085b997b5)) = box20987_6_gram21_run32 := by decide +kernel

private theorem box20987_6_gram21_run : box20987_6_gram20_left.bind (run row20987Orientation.signs 49 0x98a6987596758673857386436543637298719671537187b084b06340714085b997b591b5b57465747354715480b38073b4705470b3707640b540b340705460526570b47054707540b430b130541065745074547153717541b3707640734071407130) = box20987_6_gram21_run32 :=
  run_from_eq row20987Orientation.signs 32 17 0x98a6987596758673857386436543637298719671537187b084b06340714085b997b591b5b57465747354715480b38073b4705470b3707640b540b340705460526570b47054707540b430b130541065745074547153717541b3707640734071407130 box20987_6_gram21_run0_eq (box20987_6_gram21_run32_eq)

def box20987_6_gram21 : Tree 12 := .close 49 0x98a6987596758673857386436543637298719671537187b084b06340714085b997b591b5b57465747354715480b38073b4705470b3707640b540b340705460526570b47054707540b430b130541065745074547153717541b3707640734071407130
private theorem box20987_6_gram21_checked : box20987_6_gram21.checkToFrom row20987Orientation.signs (fun _ => false) box20987_6_gram20_left = true :=
  Tree.checkToFrom_close_eq box20987_6_gram21_run (by decide +kernel)

private theorem box20987_6_gram22_run : box20987_6_gram20_right.bind (run row20987Orientation.signs 0 0x0) = box20987_6_gram20_right :=
  run_from_zero row20987Orientation.signs 0 box20987_6_gram20_right

private def box20987_6_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_6_gram20_right 0 0 0 11 (79237316042706) false).map Grid.toRows)
private def box20987_6_gram22_left : Option (Grid 12) := box20987_6_gram22_leftRows.map Grid.ofRows
private theorem box20987_6_gram22_left_eq : splitChild? row20987Orientation.signs box20987_6_gram20_right 0 0 0 11 (79237316042706) false = box20987_6_gram22_left := by decide +kernel

private def box20987_6_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_6_gram20_right 0 0 0 11 (79237316042706) true).map Grid.toRows)
private def box20987_6_gram22_right : Option (Grid 12) := box20987_6_gram22_rightRows.map Grid.ofRows
private theorem box20987_6_gram22_right_eq : splitChild? row20987Orientation.signs box20987_6_gram20_right 0 0 0 11 (79237316042706) true = box20987_6_gram22_right := by decide +kernel

private def box20987_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_6_gram22_left.bind (run row20987Orientation.signs 8 0x703232b0b1307364b370b2706340b430))).map Grid.toRows)
private def box20987_6_gram23_run0 : Option (Grid 12) := box20987_6_gram23_run0Rows.map Grid.ofRows
private theorem box20987_6_gram23_run0_eq : (box20987_6_gram22_left.bind (run row20987Orientation.signs 8 0x703232b0b1307364b370b2706340b430)) = box20987_6_gram23_run0 := by decide +kernel

private theorem box20987_6_gram23_run : box20987_6_gram22_left.bind (run row20987Orientation.signs 8 0x703232b0b1307364b370b2706340b430) = box20987_6_gram23_run0 :=
  box20987_6_gram23_run0_eq

private def box20987_6_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_6_gram23_run0 0 0 0 7 (117697998654234) false).map Grid.toRows)
private def box20987_6_gram23_left : Option (Grid 12) := box20987_6_gram23_leftRows.map Grid.ofRows
private theorem box20987_6_gram23_left_eq : splitChild? row20987Orientation.signs box20987_6_gram23_run0 0 0 0 7 (117697998654234) false = box20987_6_gram23_left := by decide +kernel

private def box20987_6_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_6_gram23_run0 0 0 0 7 (117697998654234) true).map Grid.toRows)
private def box20987_6_gram23_right : Option (Grid 12) := box20987_6_gram23_rightRows.map Grid.ofRows
private theorem box20987_6_gram23_right_eq : splitChild? row20987Orientation.signs box20987_6_gram23_run0 0 0 0 7 (117697998654234) true = box20987_6_gram23_right := by decide +kernel

private def box20987_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_6_gram23_left.bind (run row20987Orientation.signs 32 0x938798a69875937593b4736487b3857397b196b194b1987187b086b0b6407640b3406340b14097b591b5917580b3b5736072b5327532537132b0b470b370b2707640734071407130))).map Grid.toRows)
private def box20987_6_gram24_run0 : Option (Grid 12) := box20987_6_gram24_run0Rows.map Grid.ofRows
private theorem box20987_6_gram24_run0_eq : (box20987_6_gram23_left.bind (run row20987Orientation.signs 32 0x938798a69875937593b4736487b3857397b196b194b1987187b086b0b6407640b3406340b14097b591b5917580b3b5736072b5327532537132b0b470b370b2707640734071407130)) = box20987_6_gram24_run0 := by decide +kernel

private def box20987_6_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_6_gram24_run0.bind (run row20987Orientation.signs 4 0x938798a698759375))).map Grid.toRows)
private def box20987_6_gram24_run32 : Option (Grid 12) := box20987_6_gram24_run32Rows.map Grid.ofRows
private theorem box20987_6_gram24_run32_eq : (box20987_6_gram24_run0.bind (run row20987Orientation.signs 4 0x938798a698759375)) = box20987_6_gram24_run32 := by decide +kernel

private theorem box20987_6_gram24_run : box20987_6_gram23_left.bind (run row20987Orientation.signs 36 0x938798a69875937593b4736487b3857397b196b194b1987187b086b0b6407640b3406340b14097b591b5917580b3b5736072b5327532537132b0b470b370b2707640734071407130) = box20987_6_gram24_run32 :=
  run_from_eq row20987Orientation.signs 32 4 0x938798a69875937593b4736487b3857397b196b194b1987187b086b0b6407640b3406340b14097b591b5917580b3b5736072b5327532537132b0b470b370b2707640734071407130 box20987_6_gram24_run0_eq (box20987_6_gram24_run32_eq)

def box20987_6_gram24 : Tree 12 := .close 36 0x938798a69875937593b4736487b3857397b196b194b1987187b086b0b6407640b3406340b14097b591b5917580b3b5736072b5327532537132b0b470b370b2707640734071407130
private theorem box20987_6_gram24_checked : box20987_6_gram24.checkToFrom row20987Orientation.signs (fun _ => false) box20987_6_gram23_left = true :=
  Tree.checkToFrom_close_eq box20987_6_gram24_run (by decide +kernel)

private def box20987_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_6_gram23_right.bind (run row20987Orientation.signs 28 0x53b993b8937593b4753297b194b19871537132b0b470b34097b591b5917587b3b573b53275327032537132b0b470b370b270714071307320))).map Grid.toRows)
private def box20987_6_gram25_run0 : Option (Grid 12) := box20987_6_gram25_run0Rows.map Grid.ofRows
private theorem box20987_6_gram25_run0_eq : (box20987_6_gram23_right.bind (run row20987Orientation.signs 28 0x53b993b8937593b4753297b194b19871537132b0b470b34097b591b5917587b3b573b53275327032537132b0b470b370b270714071307320)) = box20987_6_gram25_run0 := by decide +kernel

private theorem box20987_6_gram25_run : box20987_6_gram23_right.bind (run row20987Orientation.signs 28 0x53b993b8937593b4753297b194b19871537132b0b470b34097b591b5917587b3b573b53275327032537132b0b470b370b270714071307320) = box20987_6_gram25_run0 :=
  box20987_6_gram25_run0_eq

def box20987_6_gram25 : Tree 12 := .close 28 0x53b993b8937593b4753297b194b19871537132b0b470b34097b591b5917587b3b573b53275327032537132b0b470b370b270714071307320
private theorem box20987_6_gram25_checked : box20987_6_gram25.checkToFrom row20987Orientation.signs (fun _ => false) box20987_6_gram23_right = true :=
  Tree.checkToFrom_close_eq box20987_6_gram25_run (by decide +kernel)

def box20987_6_gram23 : Tree 12 := .split 8 0x703232b0b1307364b370b2706340b430 0 7 (117697998654234) box20987_6_gram24 box20987_6_gram25
private theorem box20987_6_gram23_checked : box20987_6_gram23.checkToFrom row20987Orientation.signs (fun _ => false) box20987_6_gram22_left = true :=
  Tree.checkToFrom_split_eq box20987_6_gram23_run box20987_6_gram23_left_eq box20987_6_gram23_right_eq box20987_6_gram24_checked box20987_6_gram25_checked

private def box20987_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_6_gram22_right.bind (run row20987Orientation.signs 17 0xb670b3707364764063406072703232b0b370b27076406072703232b0b370b2707640))).map Grid.toRows)
private def box20987_6_gram26_run0 : Option (Grid 12) := box20987_6_gram26_run0Rows.map Grid.ofRows
private theorem box20987_6_gram26_run0_eq : (box20987_6_gram22_right.bind (run row20987Orientation.signs 17 0xb670b3707364764063406072703232b0b370b27076406072703232b0b370b2707640)) = box20987_6_gram26_run0 := by decide +kernel

private theorem box20987_6_gram26_run : box20987_6_gram22_right.bind (run row20987Orientation.signs 17 0xb670b3707364764063406072703232b0b370b27076406072703232b0b370b2707640) = box20987_6_gram26_run0 :=
  box20987_6_gram26_run0_eq

private def box20987_6_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_6_gram26_run0 0 0 0 7 (117813193690338) false).map Grid.toRows)
private def box20987_6_gram26_left : Option (Grid 12) := box20987_6_gram26_leftRows.map Grid.ofRows
private theorem box20987_6_gram26_left_eq : splitChild? row20987Orientation.signs box20987_6_gram26_run0 0 0 0 7 (117813193690338) false = box20987_6_gram26_left := by decide +kernel

private def box20987_6_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_6_gram26_run0 0 0 0 7 (117813193690338) true).map Grid.toRows)
private def box20987_6_gram26_right : Option (Grid 12) := box20987_6_gram26_rightRows.map Grid.ofRows
private theorem box20987_6_gram26_right_eq : splitChild? row20987Orientation.signs box20987_6_gram26_run0 0 0 0 7 (117813193690338) true = box20987_6_gram26_right := by decide +kernel

private def box20987_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_6_gram26_left.bind (run row20987Orientation.signs 32 0x918798a691b587959785987597b38673b5738573817396b19871937187b086b0b6407640b3406340b140614085b993b893b797b591b59175736480b3b57380736072b5327532537132b0b470b370b270b460764073407140b1307130))).map Grid.toRows)
private def box20987_6_gram27_run0 : Option (Grid 12) := box20987_6_gram27_run0Rows.map Grid.ofRows
private theorem box20987_6_gram27_run0_eq : (box20987_6_gram26_left.bind (run row20987Orientation.signs 32 0x918798a691b587959785987597b38673b5738573817396b19871937187b086b0b6407640b3406340b140614085b993b893b797b591b59175736480b3b57380736072b5327532537132b0b470b370b270b460764073407140b1307130)) = box20987_6_gram27_run0 := by decide +kernel

private def box20987_6_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_6_gram27_run0.bind (run row20987Orientation.signs 14 0x918798a691b587959785987597b38673b5738573817396b198719371))).map Grid.toRows)
private def box20987_6_gram27_run32 : Option (Grid 12) := box20987_6_gram27_run32Rows.map Grid.ofRows
private theorem box20987_6_gram27_run32_eq : (box20987_6_gram27_run0.bind (run row20987Orientation.signs 14 0x918798a691b587959785987597b38673b5738573817396b198719371)) = box20987_6_gram27_run32 := by decide +kernel

private theorem box20987_6_gram27_run : box20987_6_gram26_left.bind (run row20987Orientation.signs 46 0x918798a691b587959785987597b38673b5738573817396b19871937187b086b0b6407640b3406340b140614085b993b893b797b591b59175736480b3b57380736072b5327532537132b0b470b370b270b460764073407140b1307130) = box20987_6_gram27_run32 :=
  run_from_eq row20987Orientation.signs 32 14 0x918798a691b587959785987597b38673b5738573817396b19871937187b086b0b6407640b3406340b140614085b993b893b797b591b59175736480b3b57380736072b5327532537132b0b470b370b270b460764073407140b1307130 box20987_6_gram27_run0_eq (box20987_6_gram27_run32_eq)

def box20987_6_gram27 : Tree 12 := .close 46 0x918798a691b587959785987597b38673b5738573817396b19871937187b086b0b6407640b3406340b140614085b993b893b797b591b59175736480b3b57380736072b5327532537132b0b470b370b270b460764073407140b1307130
private theorem box20987_6_gram27_checked : box20987_6_gram27.checkToFrom row20987Orientation.signs (fun _ => false) box20987_6_gram26_left = true :=
  Tree.checkToFrom_close_eq box20987_6_gram27_run (by decide +kernel)

private def box20987_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_6_gram26_right.bind (run row20987Orientation.signs 32 0x93b898a6937593b47364753297b196b194b19871537186b032b0b670b470b370764071406140b130b32097b591b5917587b380b3b573b2736072b53275327032537132b0b370b270b46076407140b13071307320))).map Grid.toRows)
private def box20987_6_gram28_run0 : Option (Grid 12) := box20987_6_gram28_run0Rows.map Grid.ofRows
private theorem box20987_6_gram28_run0_eq : (box20987_6_gram26_right.bind (run row20987Orientation.signs 32 0x93b898a6937593b47364753297b196b194b19871537186b032b0b670b470b370764071406140b130b32097b591b5917587b380b3b573b2736072b53275327032537132b0b370b270b46076407140b13071307320)) = box20987_6_gram28_run0 := by decide +kernel

private def box20987_6_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_6_gram28_run0.bind (run row20987Orientation.signs 10 0x93b898a6937593b47364753297b196b194b19871))).map Grid.toRows)
private def box20987_6_gram28_run32 : Option (Grid 12) := box20987_6_gram28_run32Rows.map Grid.ofRows
private theorem box20987_6_gram28_run32_eq : (box20987_6_gram28_run0.bind (run row20987Orientation.signs 10 0x93b898a6937593b47364753297b196b194b19871)) = box20987_6_gram28_run32 := by decide +kernel

private theorem box20987_6_gram28_run : box20987_6_gram26_right.bind (run row20987Orientation.signs 42 0x93b898a6937593b47364753297b196b194b19871537186b032b0b670b470b370764071406140b130b32097b591b5917587b380b3b573b2736072b53275327032537132b0b370b270b46076407140b13071307320) = box20987_6_gram28_run32 :=
  run_from_eq row20987Orientation.signs 32 10 0x93b898a6937593b47364753297b196b194b19871537186b032b0b670b470b370764071406140b130b32097b591b5917587b380b3b573b2736072b53275327032537132b0b370b270b46076407140b13071307320 box20987_6_gram28_run0_eq (box20987_6_gram28_run32_eq)

def box20987_6_gram28 : Tree 12 := .close 42 0x93b898a6937593b47364753297b196b194b19871537186b032b0b670b470b370764071406140b130b32097b591b5917587b380b3b573b2736072b53275327032537132b0b370b270b46076407140b13071307320
private theorem box20987_6_gram28_checked : box20987_6_gram28.checkToFrom row20987Orientation.signs (fun _ => false) box20987_6_gram26_right = true :=
  Tree.checkToFrom_close_eq box20987_6_gram28_run (by decide +kernel)

def box20987_6_gram26 : Tree 12 := .split 17 0xb670b3707364764063406072703232b0b370b27076406072703232b0b370b2707640 0 7 (117813193690338) box20987_6_gram27 box20987_6_gram28
private theorem box20987_6_gram26_checked : box20987_6_gram26.checkToFrom row20987Orientation.signs (fun _ => false) box20987_6_gram22_right = true :=
  Tree.checkToFrom_split_eq box20987_6_gram26_run box20987_6_gram26_left_eq box20987_6_gram26_right_eq box20987_6_gram27_checked box20987_6_gram28_checked

def box20987_6_gram22 : Tree 12 := .split 0 0x0 0 11 (79237316042706) box20987_6_gram23 box20987_6_gram26
private theorem box20987_6_gram22_checked : box20987_6_gram22.checkToFrom row20987Orientation.signs (fun _ => false) box20987_6_gram20_right = true :=
  Tree.checkToFrom_split_eq box20987_6_gram22_run box20987_6_gram22_left_eq box20987_6_gram22_right_eq box20987_6_gram23_checked box20987_6_gram26_checked

def box20987_6_gram20 : Tree 12 := .split 1 0xb672 0 7 (105787826296273) box20987_6_gram21 box20987_6_gram22
private theorem box20987_6_gram20_checked : box20987_6_gram20.checkToFrom row20987Orientation.signs (fun _ => false) box20987_6_gram19_left = true :=
  Tree.checkToFrom_split_eq box20987_6_gram20_run box20987_6_gram20_left_eq box20987_6_gram20_right_eq box20987_6_gram21_checked box20987_6_gram22_checked

private def box20987_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_6_gram19_right.bind (run row20987Orientation.signs 2 0xb672b270))).map Grid.toRows)
private def box20987_6_gram29_run0 : Option (Grid 12) := box20987_6_gram29_run0Rows.map Grid.ofRows
private theorem box20987_6_gram29_run0_eq : (box20987_6_gram19_right.bind (run row20987Orientation.signs 2 0xb672b270)) = box20987_6_gram29_run0 := by decide +kernel

private theorem box20987_6_gram29_run : box20987_6_gram19_right.bind (run row20987Orientation.signs 2 0xb672b270) = box20987_6_gram29_run0 :=
  box20987_6_gram29_run0_eq

private def box20987_6_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_6_gram29_run0 0 0 0 7 (105787826296273) false).map Grid.toRows)
private def box20987_6_gram29_left : Option (Grid 12) := box20987_6_gram29_leftRows.map Grid.ofRows
private theorem box20987_6_gram29_left_eq : splitChild? row20987Orientation.signs box20987_6_gram29_run0 0 0 0 7 (105787826296273) false = box20987_6_gram29_left := by decide +kernel

private def box20987_6_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_6_gram29_run0 0 0 0 7 (105787826296273) true).map Grid.toRows)
private def box20987_6_gram29_right : Option (Grid 12) := box20987_6_gram29_rightRows.map Grid.ofRows
private theorem box20987_6_gram29_right_eq : splitChild? row20987Orientation.signs box20987_6_gram29_run0 0 0 0 7 (105787826296273) true = box20987_6_gram29_right := by decide +kernel

private def box20987_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_6_gram29_left.bind (run row20987Orientation.signs 32 0xa795a785a765a584a76485738753845387b084b0b47085a6a48697b584b5b57465747354705486738573807384636543637287b18671537187b0b47054707640b5406340b140714050747354715470546052534150416570b47054707540b430b13065745074807354717541b37032707640734071407130))).map Grid.toRows)
private def box20987_6_gram30_run0 : Option (Grid 12) := box20987_6_gram30_run0Rows.map Grid.ofRows
private theorem box20987_6_gram30_run0_eq : (box20987_6_gram29_left.bind (run row20987Orientation.signs 32 0xa795a785a765a584a76485738753845387b084b0b47085a6a48697b584b5b57465747354705486738573807384636543637287b18671537187b0b47054707640b5406340b140714050747354715470546052534150416570b47054707540b430b13065745074807354717541b37032707640734071407130)) = box20987_6_gram30_run0 := by decide +kernel

private def box20987_6_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_6_gram30_run0.bind (run row20987Orientation.signs 28 0xa795a785a765a584a76485738753845387b084b0b47085a6a48697b584b5b57465747354705486738573807384636543637287b186715371))).map Grid.toRows)
private def box20987_6_gram30_run32 : Option (Grid 12) := box20987_6_gram30_run32Rows.map Grid.ofRows
private theorem box20987_6_gram30_run32_eq : (box20987_6_gram30_run0.bind (run row20987Orientation.signs 28 0xa795a785a765a584a76485738753845387b084b0b47085a6a48697b584b5b57465747354705486738573807384636543637287b186715371)) = box20987_6_gram30_run32 := by decide +kernel

private theorem box20987_6_gram30_run : box20987_6_gram29_left.bind (run row20987Orientation.signs 60 0xa795a785a765a584a76485738753845387b084b0b47085a6a48697b584b5b57465747354705486738573807384636543637287b18671537187b0b47054707640b5406340b140714050747354715470546052534150416570b47054707540b430b13065745074807354717541b37032707640734071407130) = box20987_6_gram30_run32 :=
  run_from_eq row20987Orientation.signs 32 28 0xa795a785a765a584a76485738753845387b084b0b47085a6a48697b584b5b57465747354705486738573807384636543637287b18671537187b0b47054707640b5406340b140714050747354715470546052534150416570b47054707540b430b13065745074807354717541b37032707640734071407130 box20987_6_gram30_run0_eq (box20987_6_gram30_run32_eq)

def box20987_6_gram30 : Tree 12 := .close 60 0xa795a785a765a584a76485738753845387b084b0b47085a6a48697b584b5b57465747354705486738573807384636543637287b18671537187b0b47054707640b5406340b140714050747354715470546052534150416570b47054707540b430b13065745074807354717541b37032707640734071407130
private theorem box20987_6_gram30_checked : box20987_6_gram30.checkToFrom row20987Orientation.signs (fun _ => false) box20987_6_gram29_left = true :=
  Tree.checkToFrom_close_eq box20987_6_gram30_run (by decide +kernel)

private theorem box20987_6_gram31_run : box20987_6_gram29_right.bind (run row20987Orientation.signs 0 0x0) = box20987_6_gram29_right :=
  run_from_zero row20987Orientation.signs 0 box20987_6_gram29_right

private def box20987_6_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_6_gram29_right 0 0 0 11 (115562064169659) false).map Grid.toRows)
private def box20987_6_gram31_left : Option (Grid 12) := box20987_6_gram31_leftRows.map Grid.ofRows
private theorem box20987_6_gram31_left_eq : splitChild? row20987Orientation.signs box20987_6_gram29_right 0 0 0 11 (115562064169659) false = box20987_6_gram31_left := by decide +kernel

private def box20987_6_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_6_gram29_right 0 0 0 11 (115562064169659) true).map Grid.toRows)
private def box20987_6_gram31_right : Option (Grid 12) := box20987_6_gram31_rightRows.map Grid.ofRows
private theorem box20987_6_gram31_right_eq : splitChild? row20987Orientation.signs box20987_6_gram29_right 0 0 0 11 (115562064169659) true = box20987_6_gram31_right := by decide +kernel

private def box20987_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_6_gram31_left.bind (run row20987Orientation.signs 27 0x703232b0b670b370b270764073646072703232b0b3707640634073646072703232b0b370b270764063406072703232b0b370b2707640))).map Grid.toRows)
private def box20987_6_gram32_run0 : Option (Grid 12) := box20987_6_gram32_run0Rows.map Grid.ofRows
private theorem box20987_6_gram32_run0_eq : (box20987_6_gram31_left.bind (run row20987Orientation.signs 27 0x703232b0b670b370b270764073646072703232b0b3707640634073646072703232b0b370b270764063406072703232b0b370b2707640)) = box20987_6_gram32_run0 := by decide +kernel

private theorem box20987_6_gram32_run : box20987_6_gram31_left.bind (run row20987Orientation.signs 27 0x703232b0b670b370b270764073646072703232b0b3707640634073646072703232b0b370b270764063406072703232b0b370b2707640) = box20987_6_gram32_run0 :=
  box20987_6_gram32_run0_eq

private def box20987_6_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_6_gram32_run0 0 0 0 7 (118033041220172) false).map Grid.toRows)
private def box20987_6_gram32_left : Option (Grid 12) := box20987_6_gram32_leftRows.map Grid.ofRows
private theorem box20987_6_gram32_left_eq : splitChild? row20987Orientation.signs box20987_6_gram32_run0 0 0 0 7 (118033041220172) false = box20987_6_gram32_left := by decide +kernel

private def box20987_6_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_6_gram32_run0 0 0 0 7 (118033041220172) true).map Grid.toRows)
private def box20987_6_gram32_right : Option (Grid 12) := box20987_6_gram32_rightRows.map Grid.ofRows
private theorem box20987_6_gram32_right_eq : splitChild? row20987Orientation.signs box20987_6_gram32_run0 0 0 0 7 (118033041220172) true = box20987_6_gram32_right := by decide +kernel

private def box20987_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_6_gram32_left.bind (run row20987Orientation.signs 32 0xa9859875a584985498738573975387538453753294b1537187b084b0327085b993b893b7a48697b591b594757364b57384638643804398b25471537184b082b07640b3406340b14080b380736072b5327532b470b370b2703270b460764073407140b1307130))).map Grid.toRows)
private def box20987_6_gram33_run0 : Option (Grid 12) := box20987_6_gram33_run0Rows.map Grid.ofRows
private theorem box20987_6_gram33_run0_eq : (box20987_6_gram32_left.bind (run row20987Orientation.signs 32 0xa9859875a584985498738573975387538453753294b1537187b084b0327085b993b893b7a48697b591b594757364b57384638643804398b25471537184b082b07640b3406340b14080b380736072b5327532b470b370b2703270b460764073407140b1307130)) = box20987_6_gram33_run0 := by decide +kernel

private def box20987_6_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_6_gram33_run0.bind (run row20987Orientation.signs 19 0xa9859875a584985498738573975387538453753294b1537187b084b0327085b993b893b7a486))).map Grid.toRows)
private def box20987_6_gram33_run32 : Option (Grid 12) := box20987_6_gram33_run32Rows.map Grid.ofRows
private theorem box20987_6_gram33_run32_eq : (box20987_6_gram33_run0.bind (run row20987Orientation.signs 19 0xa9859875a584985498738573975387538453753294b1537187b084b0327085b993b893b7a486)) = box20987_6_gram33_run32 := by decide +kernel

private theorem box20987_6_gram33_run : box20987_6_gram32_left.bind (run row20987Orientation.signs 51 0xa9859875a584985498738573975387538453753294b1537187b084b0327085b993b893b7a48697b591b594757364b57384638643804398b25471537184b082b07640b3406340b14080b380736072b5327532b470b370b2703270b460764073407140b1307130) = box20987_6_gram33_run32 :=
  run_from_eq row20987Orientation.signs 32 19 0xa9859875a584985498738573975387538453753294b1537187b084b0327085b993b893b7a48697b591b594757364b57384638643804398b25471537184b082b07640b3406340b14080b380736072b5327532b470b370b2703270b460764073407140b1307130 box20987_6_gram33_run0_eq (box20987_6_gram33_run32_eq)

def box20987_6_gram33 : Tree 12 := .close 51 0xa9859875a584985498738573975387538453753294b1537187b084b0327085b993b893b7a48697b591b594757364b57384638643804398b25471537184b082b07640b3406340b14080b380736072b5327532b470b370b2703270b460764073407140b1307130
private theorem box20987_6_gram33_checked : box20987_6_gram33.checkToFrom row20987Orientation.signs (fun _ => false) box20987_6_gram32_left = true :=
  Tree.checkToFrom_close_eq box20987_6_gram33_run (by decide +kernel)

private def box20987_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_6_gram32_right.bind (run row20987Orientation.signs 32 0xb043b3828251b470321085b998a682b3b573857381732173b532703296b19871537187b086b0b670b370b270764071406140b1302130b320321097b591b5917580b3b573217380736072b5327532703282b1537182b032b0b370b270b46076407140b130713021307320))).map Grid.toRows)
private def box20987_6_gram34_run0 : Option (Grid 12) := box20987_6_gram34_run0Rows.map Grid.ofRows
private theorem box20987_6_gram34_run0_eq : (box20987_6_gram32_right.bind (run row20987Orientation.signs 32 0xb043b3828251b470321085b998a682b3b573857381732173b532703296b19871537187b086b0b670b370b270764071406140b1302130b320321097b591b5917580b3b573217380736072b5327532703282b1537182b032b0b370b270b46076407140b130713021307320)) = box20987_6_gram34_run0 := by decide +kernel

private def box20987_6_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_6_gram34_run0.bind (run row20987Orientation.signs 21 0xb043b3828251b470321085b998a682b3b573857381732173b532703296b19871537187b086b0b670b370))).map Grid.toRows)
private def box20987_6_gram34_run32 : Option (Grid 12) := box20987_6_gram34_run32Rows.map Grid.ofRows
private theorem box20987_6_gram34_run32_eq : (box20987_6_gram34_run0.bind (run row20987Orientation.signs 21 0xb043b3828251b470321085b998a682b3b573857381732173b532703296b19871537187b086b0b670b370)) = box20987_6_gram34_run32 := by decide +kernel

private theorem box20987_6_gram34_run : box20987_6_gram32_right.bind (run row20987Orientation.signs 53 0xb043b3828251b470321085b998a682b3b573857381732173b532703296b19871537187b086b0b670b370b270764071406140b1302130b320321097b591b5917580b3b573217380736072b5327532703282b1537182b032b0b370b270b46076407140b130713021307320) = box20987_6_gram34_run32 :=
  run_from_eq row20987Orientation.signs 32 21 0xb043b3828251b470321085b998a682b3b573857381732173b532703296b19871537187b086b0b670b370b270764071406140b1302130b320321097b591b5917580b3b573217380736072b5327532703282b1537182b032b0b370b270b46076407140b130713021307320 box20987_6_gram34_run0_eq (box20987_6_gram34_run32_eq)

def box20987_6_gram34 : Tree 12 := .close 53 0xb043b3828251b470321085b998a682b3b573857381732173b532703296b19871537187b086b0b670b370b270764071406140b1302130b320321097b591b5917580b3b573217380736072b5327532703282b1537182b032b0b370b270b46076407140b130713021307320
private theorem box20987_6_gram34_checked : box20987_6_gram34.checkToFrom row20987Orientation.signs (fun _ => false) box20987_6_gram32_right = true :=
  Tree.checkToFrom_close_eq box20987_6_gram34_run (by decide +kernel)

def box20987_6_gram32 : Tree 12 := .split 27 0x703232b0b670b370b270764073646072703232b0b3707640634073646072703232b0b370b270764063406072703232b0b370b2707640 0 7 (118033041220172) box20987_6_gram33 box20987_6_gram34
private theorem box20987_6_gram32_checked : box20987_6_gram32.checkToFrom row20987Orientation.signs (fun _ => false) box20987_6_gram31_left = true :=
  Tree.checkToFrom_split_eq box20987_6_gram32_run box20987_6_gram32_left_eq box20987_6_gram32_right_eq box20987_6_gram33_checked box20987_6_gram34_checked

private def box20987_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_6_gram31_right.bind (run row20987Orientation.signs 25 0x6072703232b0b670b370b270764073646072703232b0b370b270764073646072764063406072703287b032b0b370b2707640))).map Grid.toRows)
private def box20987_6_gram35_run0 : Option (Grid 12) := box20987_6_gram35_run0Rows.map Grid.ofRows
private theorem box20987_6_gram35_run0_eq : (box20987_6_gram31_right.bind (run row20987Orientation.signs 25 0x6072703232b0b670b370b270764073646072703232b0b370b270764073646072764063406072703287b032b0b370b2707640)) = box20987_6_gram35_run0 := by decide +kernel

private theorem box20987_6_gram35_run : box20987_6_gram31_right.bind (run row20987Orientation.signs 25 0x6072703232b0b670b370b270764073646072703232b0b370b270764073646072764063406072703287b032b0b370b2707640) = box20987_6_gram35_run0 :=
  box20987_6_gram35_run0_eq

private def box20987_6_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_6_gram35_run0 0 0 0 7 (118289034936462) false).map Grid.toRows)
private def box20987_6_gram35_left : Option (Grid 12) := box20987_6_gram35_leftRows.map Grid.ofRows
private theorem box20987_6_gram35_left_eq : splitChild? row20987Orientation.signs box20987_6_gram35_run0 0 0 0 7 (118289034936462) false = box20987_6_gram35_left := by decide +kernel

private def box20987_6_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_6_gram35_run0 0 0 0 7 (118289034936462) true).map Grid.toRows)
private def box20987_6_gram35_right : Option (Grid 12) := box20987_6_gram35_rightRows.map Grid.ofRows
private theorem box20987_6_gram35_right_eq : splitChild? row20987Orientation.signs box20987_6_gram35_run0 0 0 0 7 (118289034936462) true = box20987_6_gram35_right := by decide +kernel

private def box20987_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_6_gram35_left.bind (run row20987Orientation.signs 32 0xa9859875a58498548573975387538453753294b198715471537187b084b03270b13085b993b893b7b387a48697b591b59475736484638643804398b263727532b57187b084b082b07640b540b3406340b1409275736480b38073637260727532547153715071b470b370b2703270b4607640734071407130))).map Grid.toRows)
private def box20987_6_gram36_run0 : Option (Grid 12) := box20987_6_gram36_run0Rows.map Grid.ofRows
private theorem box20987_6_gram36_run0_eq : (box20987_6_gram35_left.bind (run row20987Orientation.signs 32 0xa9859875a58498548573975387538453753294b198715471537187b084b03270b13085b993b893b7b387a48697b591b59475736484638643804398b263727532b57187b084b082b07640b540b3406340b1409275736480b38073637260727532547153715071b470b370b2703270b4607640734071407130)) = box20987_6_gram36_run0 := by decide +kernel

private def box20987_6_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_6_gram36_run0.bind (run row20987Orientation.signs 28 0xa9859875a58498548573975387538453753294b198715471537187b084b03270b13085b993b893b7b387a48697b591b59475736484638643))).map Grid.toRows)
private def box20987_6_gram36_run32 : Option (Grid 12) := box20987_6_gram36_run32Rows.map Grid.ofRows
private theorem box20987_6_gram36_run32_eq : (box20987_6_gram36_run0.bind (run row20987Orientation.signs 28 0xa9859875a58498548573975387538453753294b198715471537187b084b03270b13085b993b893b7b387a48697b591b59475736484638643)) = box20987_6_gram36_run32 := by decide +kernel

private theorem box20987_6_gram36_run : box20987_6_gram35_left.bind (run row20987Orientation.signs 60 0xa9859875a58498548573975387538453753294b198715471537187b084b03270b13085b993b893b7b387a48697b591b59475736484638643804398b263727532b57187b084b082b07640b540b3406340b1409275736480b38073637260727532547153715071b470b370b2703270b4607640734071407130) = box20987_6_gram36_run32 :=
  run_from_eq row20987Orientation.signs 32 28 0xa9859875a58498548573975387538453753294b198715471537187b084b03270b13085b993b893b7b387a48697b591b59475736484638643804398b263727532b57187b084b082b07640b540b3406340b1409275736480b38073637260727532547153715071b470b370b2703270b4607640734071407130 box20987_6_gram36_run0_eq (box20987_6_gram36_run32_eq)

def box20987_6_gram36 : Tree 12 := .close 60 0xa9859875a58498548573975387538453753294b198715471537187b084b03270b13085b993b893b7b387a48697b591b59475736484638643804398b263727532b57187b084b082b07640b540b3406340b1409275736480b38073637260727532547153715071b470b370b2703270b4607640734071407130
private theorem box20987_6_gram36_checked : box20987_6_gram36.checkToFrom row20987Orientation.signs (fun _ => false) box20987_6_gram35_left = true :=
  Tree.checkToFrom_close_eq box20987_6_gram36_run (by decide +kernel)

private def box20987_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_6_gram35_right.bind (run row20987Orientation.signs 32 0x85b98573b532753287b19871b571537187b0b370b270b160b34071406140b130321097b591b5917573648173217380736072b5327532703287b1b5715371806186b0b670b470b370b2707640634071406140b430b1302130b320321080b3817321736072703287b1b370b270327076407140b130713021307320))).map Grid.toRows)
private def box20987_6_gram37_run0 : Option (Grid 12) := box20987_6_gram37_run0Rows.map Grid.ofRows
private theorem box20987_6_gram37_run0_eq : (box20987_6_gram35_right.bind (run row20987Orientation.signs 32 0x85b98573b532753287b19871b571537187b0b370b270b160b34071406140b130321097b591b5917573648173217380736072b5327532703287b1b5715371806186b0b670b470b370b2707640634071406140b430b1302130b320321080b3817321736072703287b1b370b270327076407140b130713021307320)) = box20987_6_gram37_run0 := by decide +kernel

private def box20987_6_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_6_gram37_run0.bind (run row20987Orientation.signs 29 0x85b98573b532753287b19871b571537187b0b370b270b160b34071406140b130321097b591b5917573648173217380736072b5327532703287b1))).map Grid.toRows)
private def box20987_6_gram37_run32 : Option (Grid 12) := box20987_6_gram37_run32Rows.map Grid.ofRows
private theorem box20987_6_gram37_run32_eq : (box20987_6_gram37_run0.bind (run row20987Orientation.signs 29 0x85b98573b532753287b19871b571537187b0b370b270b160b34071406140b130321097b591b5917573648173217380736072b5327532703287b1)) = box20987_6_gram37_run32 := by decide +kernel

private theorem box20987_6_gram37_run : box20987_6_gram35_right.bind (run row20987Orientation.signs 61 0x85b98573b532753287b19871b571537187b0b370b270b160b34071406140b130321097b591b5917573648173217380736072b5327532703287b1b5715371806186b0b670b470b370b2707640634071406140b430b1302130b320321080b3817321736072703287b1b370b270327076407140b130713021307320) = box20987_6_gram37_run32 :=
  run_from_eq row20987Orientation.signs 32 29 0x85b98573b532753287b19871b571537187b0b370b270b160b34071406140b130321097b591b5917573648173217380736072b5327532703287b1b5715371806186b0b670b470b370b2707640634071406140b430b1302130b320321080b3817321736072703287b1b370b270327076407140b130713021307320 box20987_6_gram37_run0_eq (box20987_6_gram37_run32_eq)

def box20987_6_gram37 : Tree 12 := .close 61 0x85b98573b532753287b19871b571537187b0b370b270b160b34071406140b130321097b591b5917573648173217380736072b5327532703287b1b5715371806186b0b670b470b370b2707640634071406140b430b1302130b320321080b3817321736072703287b1b370b270327076407140b130713021307320
private theorem box20987_6_gram37_checked : box20987_6_gram37.checkToFrom row20987Orientation.signs (fun _ => false) box20987_6_gram35_right = true :=
  Tree.checkToFrom_close_eq box20987_6_gram37_run (by decide +kernel)

def box20987_6_gram35 : Tree 12 := .split 25 0x6072703232b0b670b370b270764073646072703232b0b370b270764073646072764063406072703287b032b0b370b2707640 0 7 (118289034936462) box20987_6_gram36 box20987_6_gram37
private theorem box20987_6_gram35_checked : box20987_6_gram35.checkToFrom row20987Orientation.signs (fun _ => false) box20987_6_gram31_right = true :=
  Tree.checkToFrom_split_eq box20987_6_gram35_run box20987_6_gram35_left_eq box20987_6_gram35_right_eq box20987_6_gram36_checked box20987_6_gram37_checked

def box20987_6_gram31 : Tree 12 := .split 0 0x0 0 11 (115562064169659) box20987_6_gram32 box20987_6_gram35
private theorem box20987_6_gram31_checked : box20987_6_gram31.checkToFrom row20987Orientation.signs (fun _ => false) box20987_6_gram29_right = true :=
  Tree.checkToFrom_split_eq box20987_6_gram31_run box20987_6_gram31_left_eq box20987_6_gram31_right_eq box20987_6_gram32_checked box20987_6_gram35_checked

def box20987_6_gram29 : Tree 12 := .split 2 0xb672b270 0 7 (105787826296273) box20987_6_gram30 box20987_6_gram31
private theorem box20987_6_gram29_checked : box20987_6_gram29.checkToFrom row20987Orientation.signs (fun _ => false) box20987_6_gram19_right = true :=
  Tree.checkToFrom_split_eq box20987_6_gram29_run box20987_6_gram29_left_eq box20987_6_gram29_right_eq box20987_6_gram30_checked box20987_6_gram31_checked

def box20987_6_gram19 : Tree 12 := .split 1 0x7640 0 11 (97399690106183) box20987_6_gram20 box20987_6_gram29
private theorem box20987_6_gram19_checked : box20987_6_gram19.checkToFrom row20987Orientation.signs (fun _ => false) box20987_6_gram17_right = true :=
  Tree.checkToFrom_split_eq box20987_6_gram19_run box20987_6_gram19_left_eq box20987_6_gram19_right_eq box20987_6_gram20_checked box20987_6_gram29_checked

def box20987_6_gram17 : Tree 12 := .split 0 0x0 0 7 (79481859569847) box20987_6_gram18 box20987_6_gram19
theorem box20987_6_gram17_checked : box20987_6_gram17.checkToFrom row20987Orientation.signs (fun _ => false) box20987_6_gram16_left = true :=
  Tree.checkToFrom_split_eq box20987_6_gram17_run box20987_6_gram17_left_eq box20987_6_gram17_right_eq box20987_6_gram18_checked box20987_6_gram19_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
