module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box08.Bounds

/-! # Gram checks for row 20987 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box20987_8_gram17_run : box20987_8_gram16_left.bind (run row20987Orientation.signs 0 0x0) = box20987_8_gram16_left :=
  run_from_zero row20987Orientation.signs 0 box20987_8_gram16_left

private def box20987_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_8_gram16_left 0 0 0 7 (78893965651621) false).map Grid.toRows)
private def box20987_8_gram17_left : Option (Grid 12) := box20987_8_gram17_leftRows.map Grid.ofRows
private theorem box20987_8_gram17_left_eq : splitChild? row20987Orientation.signs box20987_8_gram16_left 0 0 0 7 (78893965651621) false = box20987_8_gram17_left := by decide +kernel

private def box20987_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_8_gram16_left 0 0 0 7 (78893965651621) true).map Grid.toRows)
private def box20987_8_gram17_right : Option (Grid 12) := box20987_8_gram17_rightRows.map Grid.ofRows
private theorem box20987_8_gram17_right_eq : splitChild? row20987Orientation.signs box20987_8_gram16_left 0 0 0 7 (78893965651621) true = box20987_8_gram17_right := by decide +kernel

private def box20987_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_8_gram17_left.bind (run row20987Orientation.signs 3 0x754154707130))).map Grid.toRows)
private def box20987_8_gram18_run0 : Option (Grid 12) := box20987_8_gram18_run0Rows.map Grid.ofRows
private theorem box20987_8_gram18_run0_eq : (box20987_8_gram17_left.bind (run row20987Orientation.signs 3 0x754154707130)) = box20987_8_gram18_run0 := by decide +kernel

private theorem box20987_8_gram18_run : box20987_8_gram17_left.bind (run row20987Orientation.signs 3 0x754154707130) = box20987_8_gram18_run0 :=
  box20987_8_gram18_run0_eq

def box20987_8_gram18 : Tree 12 := .close 3 0x754154707130
private theorem box20987_8_gram18_checked : box20987_8_gram18.checkToFrom row20987Orientation.signs (fun _ => false) box20987_8_gram17_left = true :=
  Tree.checkToFrom_close_eq box20987_8_gram18_run (by decide +kernel)

private theorem box20987_8_gram19_run : box20987_8_gram17_right.bind (run row20987Orientation.signs 0 0x0) = box20987_8_gram17_right :=
  run_from_zero row20987Orientation.signs 0 box20987_8_gram17_right

private def box20987_8_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_8_gram17_right 0 0 0 11 (99770405414512) false).map Grid.toRows)
private def box20987_8_gram19_left : Option (Grid 12) := box20987_8_gram19_leftRows.map Grid.ofRows
private theorem box20987_8_gram19_left_eq : splitChild? row20987Orientation.signs box20987_8_gram17_right 0 0 0 11 (99770405414512) false = box20987_8_gram19_left := by decide +kernel

private def box20987_8_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_8_gram17_right 0 0 0 11 (99770405414512) true).map Grid.toRows)
private def box20987_8_gram19_right : Option (Grid 12) := box20987_8_gram19_rightRows.map Grid.ofRows
private theorem box20987_8_gram19_right_eq : splitChild? row20987Orientation.signs box20987_8_gram17_right 0 0 0 11 (99770405414512) true = box20987_8_gram19_right := by decide +kernel

private theorem box20987_8_gram20_run : box20987_8_gram19_left.bind (run row20987Orientation.signs 0 0x0) = box20987_8_gram19_left :=
  run_from_zero row20987Orientation.signs 0 box20987_8_gram19_left

private def box20987_8_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_8_gram19_left 0 0 0 7 (105063828678470) false).map Grid.toRows)
private def box20987_8_gram20_left : Option (Grid 12) := box20987_8_gram20_leftRows.map Grid.ofRows
private theorem box20987_8_gram20_left_eq : splitChild? row20987Orientation.signs box20987_8_gram19_left 0 0 0 7 (105063828678470) false = box20987_8_gram20_left := by decide +kernel

private def box20987_8_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_8_gram19_left 0 0 0 7 (105063828678470) true).map Grid.toRows)
private def box20987_8_gram20_right : Option (Grid 12) := box20987_8_gram20_rightRows.map Grid.ofRows
private theorem box20987_8_gram20_right_eq : splitChild? row20987Orientation.signs box20987_8_gram19_left 0 0 0 7 (105063828678470) true = box20987_8_gram20_right := by decide +kernel

private def box20987_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_8_gram20_left.bind (run row20987Orientation.signs 32 0x938798a693a698759675937565749854735486738573846365436372987196715371945187b086b0b67076406340714093b797b591b59475705480b380736052b370b5407540b5746574507473547054654353415041b470547076407540b430b130541050737531b370734071407130))).map Grid.toRows)
private def box20987_8_gram21_run0 : Option (Grid 12) := box20987_8_gram21_run0Rows.map Grid.ofRows
private theorem box20987_8_gram21_run0_eq : (box20987_8_gram20_left.bind (run row20987Orientation.signs 32 0x938798a693a698759675937565749854735486738573846365436372987196715371945187b086b0b67076406340714093b797b591b59475705480b380736052b370b5407540b5746574507473547054654353415041b470547076407540b430b130541050737531b370734071407130)) = box20987_8_gram21_run0 := by decide +kernel

private def box20987_8_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_8_gram21_run0.bind (run row20987Orientation.signs 24 0x938798a693a698759675937565749854735486738573846365436372987196715371945187b086b0b670764063407140))).map Grid.toRows)
private def box20987_8_gram21_run32 : Option (Grid 12) := box20987_8_gram21_run32Rows.map Grid.ofRows
private theorem box20987_8_gram21_run32_eq : (box20987_8_gram21_run0.bind (run row20987Orientation.signs 24 0x938798a693a698759675937565749854735486738573846365436372987196715371945187b086b0b670764063407140)) = box20987_8_gram21_run32 := by decide +kernel

private theorem box20987_8_gram21_run : box20987_8_gram20_left.bind (run row20987Orientation.signs 56 0x938798a693a698759675937565749854735486738573846365436372987196715371945187b086b0b67076406340714093b797b591b59475705480b380736052b370b5407540b5746574507473547054654353415041b470547076407540b430b130541050737531b370734071407130) = box20987_8_gram21_run32 :=
  run_from_eq row20987Orientation.signs 32 24 0x938798a693a698759675937565749854735486738573846365436372987196715371945187b086b0b67076406340714093b797b591b59475705480b380736052b370b5407540b5746574507473547054654353415041b470547076407540b430b130541050737531b370734071407130 box20987_8_gram21_run0_eq (box20987_8_gram21_run32_eq)

def box20987_8_gram21 : Tree 12 := .close 56 0x938798a693a698759675937565749854735486738573846365436372987196715371945187b086b0b67076406340714093b797b591b59475705480b380736052b370b5407540b5746574507473547054654353415041b470547076407540b430b130541050737531b370734071407130
private theorem box20987_8_gram21_checked : box20987_8_gram21.checkToFrom row20987Orientation.signs (fun _ => false) box20987_8_gram20_left = true :=
  Tree.checkToFrom_close_eq box20987_8_gram21_run (by decide +kernel)

private theorem box20987_8_gram22_run : box20987_8_gram20_right.bind (run row20987Orientation.signs 0 0x0) = box20987_8_gram20_right :=
  run_from_zero row20987Orientation.signs 0 box20987_8_gram20_right

private def box20987_8_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_8_gram20_right 0 0 0 11 (81880005266779) false).map Grid.toRows)
private def box20987_8_gram22_left : Option (Grid 12) := box20987_8_gram22_leftRows.map Grid.ofRows
private theorem box20987_8_gram22_left_eq : splitChild? row20987Orientation.signs box20987_8_gram20_right 0 0 0 11 (81880005266779) false = box20987_8_gram22_left := by decide +kernel

private def box20987_8_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_8_gram20_right 0 0 0 11 (81880005266779) true).map Grid.toRows)
private def box20987_8_gram22_right : Option (Grid 12) := box20987_8_gram22_rightRows.map Grid.ofRows
private theorem box20987_8_gram22_right_eq : splitChild? row20987Orientation.signs box20987_8_gram20_right 0 0 0 11 (81880005266779) true = box20987_8_gram22_right := by decide +kernel

private def box20987_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_8_gram22_left.bind (run row20987Orientation.signs 16 0x7132703232b0b370b270b1302130703232b0b370b270703232b0b370b270b430))).map Grid.toRows)
private def box20987_8_gram23_run0 : Option (Grid 12) := box20987_8_gram23_run0Rows.map Grid.ofRows
private theorem box20987_8_gram23_run0_eq : (box20987_8_gram22_left.bind (run row20987Orientation.signs 16 0x7132703232b0b370b270b1302130703232b0b370b270703232b0b370b270b430)) = box20987_8_gram23_run0 := by decide +kernel

private theorem box20987_8_gram23_run : box20987_8_gram22_left.bind (run row20987Orientation.signs 16 0x7132703232b0b370b270b1302130703232b0b370b270703232b0b370b270b430) = box20987_8_gram23_run0 :=
  box20987_8_gram23_run0_eq

private def box20987_8_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_8_gram23_run0 0 0 0 7 (116708688039730) false).map Grid.toRows)
private def box20987_8_gram23_left : Option (Grid 12) := box20987_8_gram23_leftRows.map Grid.ofRows
private theorem box20987_8_gram23_left_eq : splitChild? row20987Orientation.signs box20987_8_gram23_run0 0 0 0 7 (116708688039730) false = box20987_8_gram23_left := by decide +kernel

private def box20987_8_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_8_gram23_run0 0 0 0 7 (116708688039730) true).map Grid.toRows)
private def box20987_8_gram23_right : Option (Grid 12) := box20987_8_gram23_rightRows.map Grid.ofRows
private theorem box20987_8_gram23_right_eq : splitChild? row20987Orientation.signs box20987_8_gram23_run0 0 0 0 7 (116708688039730) true = box20987_8_gram23_right := by decide +kernel

private def box20987_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_8_gram23_left.bind (run row20987Orientation.signs 32 0x93b898a6937593b47364753297b196b194b1987187b086b0b6407640b3406340b1406140b13097b591b5917580b3b57380736072b532537132b0b470b370b270764073407140))).map Grid.toRows)
private def box20987_8_gram24_run0 : Option (Grid 12) := box20987_8_gram24_run0Rows.map Grid.ofRows
private theorem box20987_8_gram24_run0_eq : (box20987_8_gram23_left.bind (run row20987Orientation.signs 32 0x93b898a6937593b47364753297b196b194b1987187b086b0b6407640b3406340b1406140b13097b591b5917580b3b57380736072b532537132b0b470b370b270764073407140)) = box20987_8_gram24_run0 := by decide +kernel

private def box20987_8_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_8_gram24_run0.bind (run row20987Orientation.signs 3 0x93b898a69375))).map Grid.toRows)
private def box20987_8_gram24_run32 : Option (Grid 12) := box20987_8_gram24_run32Rows.map Grid.ofRows
private theorem box20987_8_gram24_run32_eq : (box20987_8_gram24_run0.bind (run row20987Orientation.signs 3 0x93b898a69375)) = box20987_8_gram24_run32 := by decide +kernel

private theorem box20987_8_gram24_run : box20987_8_gram23_left.bind (run row20987Orientation.signs 35 0x93b898a6937593b47364753297b196b194b1987187b086b0b6407640b3406340b1406140b13097b591b5917580b3b57380736072b532537132b0b470b370b270764073407140) = box20987_8_gram24_run32 :=
  run_from_eq row20987Orientation.signs 32 3 0x93b898a6937593b47364753297b196b194b1987187b086b0b6407640b3406340b1406140b13097b591b5917580b3b57380736072b532537132b0b470b370b270764073407140 box20987_8_gram24_run0_eq (box20987_8_gram24_run32_eq)

def box20987_8_gram24 : Tree 12 := .close 35 0x93b898a6937593b47364753297b196b194b1987187b086b0b6407640b3406340b1406140b13097b591b5917580b3b57380736072b532537132b0b470b370b270764073407140
private theorem box20987_8_gram24_checked : box20987_8_gram24.checkToFrom row20987Orientation.signs (fun _ => false) box20987_8_gram23_left = true :=
  Tree.checkToFrom_close_eq box20987_8_gram24_run (by decide +kernel)

private def box20987_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_8_gram23_right.bind (run row20987Orientation.signs 32 0x91b7b175917597b3b5939753b38275325371825182b032b0b3407140b13085b953b993b8b597937593b480b3b2732173b5327532703297b194b198718571537132b0b470b370b2707140b130b32097b591b5917587b3b5738073b53275327032537132b0b370b27071407320))).map Grid.toRows)
private def box20987_8_gram25_run0 : Option (Grid 12) := box20987_8_gram25_run0Rows.map Grid.ofRows
private theorem box20987_8_gram25_run0_eq : (box20987_8_gram23_right.bind (run row20987Orientation.signs 32 0x91b7b175917597b3b5939753b38275325371825182b032b0b3407140b13085b953b993b8b597937593b480b3b2732173b5327532703297b194b198718571537132b0b470b370b2707140b130b32097b591b5917587b3b5738073b53275327032537132b0b370b27071407320)) = box20987_8_gram25_run0 := by decide +kernel

private def box20987_8_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_8_gram25_run0.bind (run row20987Orientation.signs 22 0x91b7b175917597b3b5939753b38275325371825182b032b0b3407140b13085b953b993b8b597937593b480b3))).map Grid.toRows)
private def box20987_8_gram25_run32 : Option (Grid 12) := box20987_8_gram25_run32Rows.map Grid.ofRows
private theorem box20987_8_gram25_run32_eq : (box20987_8_gram25_run0.bind (run row20987Orientation.signs 22 0x91b7b175917597b3b5939753b38275325371825182b032b0b3407140b13085b953b993b8b597937593b480b3)) = box20987_8_gram25_run32 := by decide +kernel

private theorem box20987_8_gram25_run : box20987_8_gram23_right.bind (run row20987Orientation.signs 54 0x91b7b175917597b3b5939753b38275325371825182b032b0b3407140b13085b953b993b8b597937593b480b3b2732173b5327532703297b194b198718571537132b0b470b370b2707140b130b32097b591b5917587b3b5738073b53275327032537132b0b370b27071407320) = box20987_8_gram25_run32 :=
  run_from_eq row20987Orientation.signs 32 22 0x91b7b175917597b3b5939753b38275325371825182b032b0b3407140b13085b953b993b8b597937593b480b3b2732173b5327532703297b194b198718571537132b0b470b370b2707140b130b32097b591b5917587b3b5738073b53275327032537132b0b370b27071407320 box20987_8_gram25_run0_eq (box20987_8_gram25_run32_eq)

def box20987_8_gram25 : Tree 12 := .close 54 0x91b7b175917597b3b5939753b38275325371825182b032b0b3407140b13085b953b993b8b597937593b480b3b2732173b5327532703297b194b198718571537132b0b470b370b2707140b130b32097b591b5917587b3b5738073b53275327032537132b0b370b27071407320
private theorem box20987_8_gram25_checked : box20987_8_gram25.checkToFrom row20987Orientation.signs (fun _ => false) box20987_8_gram23_right = true :=
  Tree.checkToFrom_close_eq box20987_8_gram25_run (by decide +kernel)

def box20987_8_gram23 : Tree 12 := .split 16 0x7132703232b0b370b270b1302130703232b0b370b270703232b0b370b270b430 0 7 (116708688039730) box20987_8_gram24 box20987_8_gram25
private theorem box20987_8_gram23_checked : box20987_8_gram23.checkToFrom row20987Orientation.signs (fun _ => false) box20987_8_gram22_left = true :=
  Tree.checkToFrom_split_eq box20987_8_gram23_run box20987_8_gram23_left_eq box20987_8_gram23_right_eq box20987_8_gram24_checked box20987_8_gram25_checked

private def box20987_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_8_gram22_right.bind (run row20987Orientation.signs 8 0x73646072703232b0b370b2707640b430))).map Grid.toRows)
private def box20987_8_gram26_run0 : Option (Grid 12) := box20987_8_gram26_run0Rows.map Grid.ofRows
private theorem box20987_8_gram26_run0_eq : (box20987_8_gram22_right.bind (run row20987Orientation.signs 8 0x73646072703232b0b370b2707640b430)) = box20987_8_gram26_run0 := by decide +kernel

private theorem box20987_8_gram26_run : box20987_8_gram22_right.bind (run row20987Orientation.signs 8 0x73646072703232b0b370b2707640b430) = box20987_8_gram26_run0 :=
  box20987_8_gram26_run0_eq

private def box20987_8_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_8_gram26_run0 0 0 0 7 (116834295811971) false).map Grid.toRows)
private def box20987_8_gram26_left : Option (Grid 12) := box20987_8_gram26_leftRows.map Grid.ofRows
private theorem box20987_8_gram26_left_eq : splitChild? row20987Orientation.signs box20987_8_gram26_run0 0 0 0 7 (116834295811971) false = box20987_8_gram26_left := by decide +kernel

private def box20987_8_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_8_gram26_run0 0 0 0 7 (116834295811971) true).map Grid.toRows)
private def box20987_8_gram26_right : Option (Grid 12) := box20987_8_gram26_rightRows.map Grid.ofRows
private theorem box20987_8_gram26_right_eq : splitChild? row20987Orientation.signs box20987_8_gram26_run0 0 0 0 7 (116834295811971) true = box20987_8_gram26_right := by decide +kernel

private def box20987_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_8_gram26_left.bind (run row20987Orientation.signs 32 0x53b993b8937593b47364753294b198715371b3406340b140b13097b591b59175736487b3b5736072b5327532537132b0b470b370b2707640734063407140b1307130))).map Grid.toRows)
private def box20987_8_gram27_run0 : Option (Grid 12) := box20987_8_gram27_run0Rows.map Grid.ofRows
private theorem box20987_8_gram27_run0_eq : (box20987_8_gram26_left.bind (run row20987Orientation.signs 32 0x53b993b8937593b47364753294b198715371b3406340b140b13097b591b59175736487b3b5736072b5327532537132b0b470b370b2707640734063407140b1307130)) = box20987_8_gram27_run0 := by decide +kernel

private def box20987_8_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_8_gram27_run0.bind (run row20987Orientation.signs 1 0x53b9))).map Grid.toRows)
private def box20987_8_gram27_run32 : Option (Grid 12) := box20987_8_gram27_run32Rows.map Grid.ofRows
private theorem box20987_8_gram27_run32_eq : (box20987_8_gram27_run0.bind (run row20987Orientation.signs 1 0x53b9)) = box20987_8_gram27_run32 := by decide +kernel

private theorem box20987_8_gram27_run : box20987_8_gram26_left.bind (run row20987Orientation.signs 33 0x53b993b8937593b47364753294b198715371b3406340b140b13097b591b59175736487b3b5736072b5327532537132b0b470b370b2707640734063407140b1307130) = box20987_8_gram27_run32 :=
  run_from_eq row20987Orientation.signs 32 1 0x53b993b8937593b47364753294b198715371b3406340b140b13097b591b59175736487b3b5736072b5327532537132b0b470b370b2707640734063407140b1307130 box20987_8_gram27_run0_eq (box20987_8_gram27_run32_eq)

def box20987_8_gram27 : Tree 12 := .close 33 0x53b993b8937593b47364753294b198715371b3406340b140b13097b591b59175736487b3b5736072b5327532537132b0b470b370b2707640734063407140b1307130
private theorem box20987_8_gram27_checked : box20987_8_gram27.checkToFrom row20987Orientation.signs (fun _ => false) box20987_8_gram26_left = true :=
  Tree.checkToFrom_close_eq box20987_8_gram27_run (by decide +kernel)

private def box20987_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_8_gram26_right.bind (run row20987Orientation.signs 28 0x53b993b8937593b497b194b198715371b4707140b430b130b32097b591b5917587b3b573b5327532703232b0b370b2707140b13071307320))).map Grid.toRows)
private def box20987_8_gram28_run0 : Option (Grid 12) := box20987_8_gram28_run0Rows.map Grid.ofRows
private theorem box20987_8_gram28_run0_eq : (box20987_8_gram26_right.bind (run row20987Orientation.signs 28 0x53b993b8937593b497b194b198715371b4707140b430b130b32097b591b5917587b3b573b5327532703232b0b370b2707140b13071307320)) = box20987_8_gram28_run0 := by decide +kernel

private theorem box20987_8_gram28_run : box20987_8_gram26_right.bind (run row20987Orientation.signs 28 0x53b993b8937593b497b194b198715371b4707140b430b130b32097b591b5917587b3b573b5327532703232b0b370b2707140b13071307320) = box20987_8_gram28_run0 :=
  box20987_8_gram28_run0_eq

def box20987_8_gram28 : Tree 12 := .close 28 0x53b993b8937593b497b194b198715371b4707140b430b130b32097b591b5917587b3b573b5327532703232b0b370b2707140b13071307320
private theorem box20987_8_gram28_checked : box20987_8_gram28.checkToFrom row20987Orientation.signs (fun _ => false) box20987_8_gram26_right = true :=
  Tree.checkToFrom_close_eq box20987_8_gram28_run (by decide +kernel)

def box20987_8_gram26 : Tree 12 := .split 8 0x73646072703232b0b370b2707640b430 0 7 (116834295811971) box20987_8_gram27 box20987_8_gram28
private theorem box20987_8_gram26_checked : box20987_8_gram26.checkToFrom row20987Orientation.signs (fun _ => false) box20987_8_gram22_right = true :=
  Tree.checkToFrom_split_eq box20987_8_gram26_run box20987_8_gram26_left_eq box20987_8_gram26_right_eq box20987_8_gram27_checked box20987_8_gram28_checked

def box20987_8_gram22 : Tree 12 := .split 0 0x0 0 11 (81880005266779) box20987_8_gram23 box20987_8_gram26
private theorem box20987_8_gram22_checked : box20987_8_gram22.checkToFrom row20987Orientation.signs (fun _ => false) box20987_8_gram20_right = true :=
  Tree.checkToFrom_split_eq box20987_8_gram22_run box20987_8_gram22_left_eq box20987_8_gram22_right_eq box20987_8_gram23_checked box20987_8_gram26_checked

def box20987_8_gram20 : Tree 12 := .split 0 0x0 0 7 (105063828678470) box20987_8_gram21 box20987_8_gram22
private theorem box20987_8_gram20_checked : box20987_8_gram20.checkToFrom row20987Orientation.signs (fun _ => false) box20987_8_gram19_left = true :=
  Tree.checkToFrom_split_eq box20987_8_gram20_run box20987_8_gram20_left_eq box20987_8_gram20_right_eq box20987_8_gram21_checked box20987_8_gram22_checked

private theorem box20987_8_gram29_run : box20987_8_gram19_right.bind (run row20987Orientation.signs 0 0x0) = box20987_8_gram19_right :=
  run_from_zero row20987Orientation.signs 0 box20987_8_gram19_right

private def box20987_8_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_8_gram19_right 0 0 0 7 (105063828678470) false).map Grid.toRows)
private def box20987_8_gram29_left : Option (Grid 12) := box20987_8_gram29_leftRows.map Grid.ofRows
private theorem box20987_8_gram29_left_eq : splitChild? row20987Orientation.signs box20987_8_gram19_right 0 0 0 7 (105063828678470) false = box20987_8_gram29_left := by decide +kernel

private def box20987_8_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_8_gram19_right 0 0 0 7 (105063828678470) true).map Grid.toRows)
private def box20987_8_gram29_right : Option (Grid 12) := box20987_8_gram29_rightRows.map Grid.ofRows
private theorem box20987_8_gram29_right_eq : splitChild? row20987Orientation.signs box20987_8_gram19_right 0 0 0 7 (105063828678470) true = box20987_8_gram29_right := by decide +kernel

private def box20987_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_8_gram29_left.bind (run row20987Orientation.signs 32 0xb87585b4b58487538453537187b0b54085a6b4756574736486738573807365436372537187b084b0b47032707640b5406340714073547154705480736072605287b1537187b0547076407540b1407140b1756574507473547154705465436052534150416570b47054707640754065745074b473807360525471507175416570b3707640734071407130))).map Grid.toRows)
private def box20987_8_gram30_run0 : Option (Grid 12) := box20987_8_gram30_run0Rows.map Grid.ofRows
private theorem box20987_8_gram30_run0_eq : (box20987_8_gram29_left.bind (run row20987Orientation.signs 32 0xb87585b4b58487538453537187b0b54085a6b4756574736486738573807365436372537187b084b0b47032707640b5406340714073547154705480736072605287b1537187b0547076407540b1407140b1756574507473547154705465436052534150416570b47054707640754065745074b473807360525471507175416570b3707640734071407130)) = box20987_8_gram30_run0 := by decide +kernel

private def box20987_8_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_8_gram30_run0.bind (run row20987Orientation.signs 32 0xb87585b4b58487538453537187b0b54085a6b4756574736486738573807365436372537187b084b0b47032707640b5406340714073547154705480736072605287b1537187b054707640))).map Grid.toRows)
private def box20987_8_gram30_run32 : Option (Grid 12) := box20987_8_gram30_run32Rows.map Grid.ofRows
private theorem box20987_8_gram30_run32_eq : (box20987_8_gram30_run0.bind (run row20987Orientation.signs 32 0xb87585b4b58487538453537187b0b54085a6b4756574736486738573807365436372537187b084b0b47032707640b5406340714073547154705480736072605287b1537187b054707640)) = box20987_8_gram30_run32 := by decide +kernel

private def box20987_8_gram30_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_8_gram30_run32.bind (run row20987Orientation.signs 5 0xb87585b4b58487538453))).map Grid.toRows)
private def box20987_8_gram30_run64 : Option (Grid 12) := box20987_8_gram30_run64Rows.map Grid.ofRows
private theorem box20987_8_gram30_run64_eq : (box20987_8_gram30_run32.bind (run row20987Orientation.signs 5 0xb87585b4b58487538453)) = box20987_8_gram30_run64 := by decide +kernel

private theorem box20987_8_gram30_run : box20987_8_gram29_left.bind (run row20987Orientation.signs 69 0xb87585b4b58487538453537187b0b54085a6b4756574736486738573807365436372537187b084b0b47032707640b5406340714073547154705480736072605287b1537187b0547076407540b1407140b1756574507473547154705465436052534150416570b47054707640754065745074b473807360525471507175416570b3707640734071407130) = box20987_8_gram30_run64 :=
  run_from_eq row20987Orientation.signs 32 37 0xb87585b4b58487538453537187b0b54085a6b4756574736486738573807365436372537187b084b0b47032707640b5406340714073547154705480736072605287b1537187b0547076407540b1407140b1756574507473547154705465436052534150416570b47054707640754065745074b473807360525471507175416570b3707640734071407130 box20987_8_gram30_run0_eq (run_from_eq row20987Orientation.signs 32 5 0xb87585b4b58487538453537187b0b54085a6b4756574736486738573807365436372537187b084b0b47032707640b5406340714073547154705480736072605287b1537187b054707640 box20987_8_gram30_run32_eq (box20987_8_gram30_run64_eq))

def box20987_8_gram30 : Tree 12 := .close 69 0xb87585b4b58487538453537187b0b54085a6b4756574736486738573807365436372537187b084b0b47032707640b5406340714073547154705480736072605287b1537187b0547076407540b1407140b1756574507473547154705465436052534150416570b47054707640754065745074b473807360525471507175416570b3707640734071407130
private theorem box20987_8_gram30_checked : box20987_8_gram30.checkToFrom row20987Orientation.signs (fun _ => false) box20987_8_gram29_left = true :=
  Tree.checkToFrom_close_eq box20987_8_gram30_run (by decide +kernel)

private theorem box20987_8_gram31_run : box20987_8_gram29_right.bind (run row20987Orientation.signs 0 0x0) = box20987_8_gram29_right :=
  run_from_zero row20987Orientation.signs 0 box20987_8_gram29_right

private def box20987_8_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_8_gram29_right 0 0 0 11 (117660805562244) false).map Grid.toRows)
private def box20987_8_gram31_left : Option (Grid 12) := box20987_8_gram31_leftRows.map Grid.ofRows
private theorem box20987_8_gram31_left_eq : splitChild? row20987Orientation.signs box20987_8_gram29_right 0 0 0 11 (117660805562244) false = box20987_8_gram31_left := by decide +kernel

private def box20987_8_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_8_gram29_right 0 0 0 11 (117660805562244) true).map Grid.toRows)
private def box20987_8_gram31_right : Option (Grid 12) := box20987_8_gram31_rightRows.map Grid.ofRows
private theorem box20987_8_gram31_right_eq : splitChild? row20987Orientation.signs box20987_8_gram29_right 0 0 0 11 (117660805562244) true = box20987_8_gram31_right := by decide +kernel

private def box20987_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_8_gram31_left.bind (run row20987Orientation.signs 13 0x703232b0b430b130b320b370b2707364703232b0b370b2707640))).map Grid.toRows)
private def box20987_8_gram32_run0 : Option (Grid 12) := box20987_8_gram32_run0Rows.map Grid.ofRows
private theorem box20987_8_gram32_run0_eq : (box20987_8_gram31_left.bind (run row20987Orientation.signs 13 0x703232b0b430b130b320b370b2707364703232b0b370b2707640)) = box20987_8_gram32_run0 := by decide +kernel

private theorem box20987_8_gram32_run : box20987_8_gram31_left.bind (run row20987Orientation.signs 13 0x703232b0b430b130b320b370b2707364703232b0b370b2707640) = box20987_8_gram32_run0 :=
  box20987_8_gram32_run0_eq

private def box20987_8_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_8_gram32_run0 0 0 0 7 (117081323636196) false).map Grid.toRows)
private def box20987_8_gram32_left : Option (Grid 12) := box20987_8_gram32_leftRows.map Grid.ofRows
private theorem box20987_8_gram32_left_eq : splitChild? row20987Orientation.signs box20987_8_gram32_run0 0 0 0 7 (117081323636196) false = box20987_8_gram32_left := by decide +kernel

private def box20987_8_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_8_gram32_run0 0 0 0 7 (117081323636196) true).map Grid.toRows)
private def box20987_8_gram32_right : Option (Grid 12) := box20987_8_gram32_rightRows.map Grid.ofRows
private theorem box20987_8_gram32_right_eq : splitChild? row20987Orientation.signs box20987_8_gram32_run0 0 0 0 7 (117081323636196) true = box20987_8_gram32_right := by decide +kernel

private def box20987_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_8_gram32_left.bind (run row20987Orientation.signs 32 0x85b9b5738573b5327532987187b097b591b591757364b573817380737532537187b07640b3406340b14080b380736072b532b470b370b27032707640734071407130))).map Grid.toRows)
private def box20987_8_gram33_run0 : Option (Grid 12) := box20987_8_gram33_run0Rows.map Grid.ofRows
private theorem box20987_8_gram33_run0_eq : (box20987_8_gram32_left.bind (run row20987Orientation.signs 32 0x85b9b5738573b5327532987187b097b591b591757364b573817380737532537187b07640b3406340b14080b380736072b532b470b370b27032707640734071407130)) = box20987_8_gram33_run0 := by decide +kernel

private def box20987_8_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_8_gram33_run0.bind (run row20987Orientation.signs 1 0x85b9))).map Grid.toRows)
private def box20987_8_gram33_run32 : Option (Grid 12) := box20987_8_gram33_run32Rows.map Grid.ofRows
private theorem box20987_8_gram33_run32_eq : (box20987_8_gram33_run0.bind (run row20987Orientation.signs 1 0x85b9)) = box20987_8_gram33_run32 := by decide +kernel

private theorem box20987_8_gram33_run : box20987_8_gram32_left.bind (run row20987Orientation.signs 33 0x85b9b5738573b5327532987187b097b591b591757364b573817380737532537187b07640b3406340b14080b380736072b532b470b370b27032707640734071407130) = box20987_8_gram33_run32 :=
  run_from_eq row20987Orientation.signs 32 1 0x85b9b5738573b5327532987187b097b591b591757364b573817380737532537187b07640b3406340b14080b380736072b532b470b370b27032707640734071407130 box20987_8_gram33_run0_eq (box20987_8_gram33_run32_eq)

def box20987_8_gram33 : Tree 12 := .close 33 0x85b9b5738573b5327532987187b097b591b591757364b573817380737532537187b07640b3406340b14080b380736072b532b470b370b27032707640734071407130
private theorem box20987_8_gram33_checked : box20987_8_gram33.checkToFrom row20987Orientation.signs (fun _ => false) box20987_8_gram32_left = true :=
  Tree.checkToFrom_close_eq box20987_8_gram33_run (by decide +kernel)

private def box20987_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_8_gram32_right.bind (run row20987Orientation.signs 32 0x32b882b7b28387538253b320321085b9b57385732173b5329871537187b082b0b27071402130b32097b591b5917580b3b57382738073b53275327032537132b0b370b270714071307320))).map Grid.toRows)
private def box20987_8_gram34_run0 : Option (Grid 12) := box20987_8_gram34_run0Rows.map Grid.ofRows
private theorem box20987_8_gram34_run0_eq : (box20987_8_gram32_right.bind (run row20987Orientation.signs 32 0x32b882b7b28387538253b320321085b9b57385732173b5329871537187b082b0b27071402130b32097b591b5917580b3b57382738073b53275327032537132b0b370b270714071307320)) = box20987_8_gram34_run0 := by decide +kernel

private def box20987_8_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_8_gram34_run0.bind (run row20987Orientation.signs 5 0x32b882b7b28387538253))).map Grid.toRows)
private def box20987_8_gram34_run32 : Option (Grid 12) := box20987_8_gram34_run32Rows.map Grid.ofRows
private theorem box20987_8_gram34_run32_eq : (box20987_8_gram34_run0.bind (run row20987Orientation.signs 5 0x32b882b7b28387538253)) = box20987_8_gram34_run32 := by decide +kernel

private theorem box20987_8_gram34_run : box20987_8_gram32_right.bind (run row20987Orientation.signs 37 0x32b882b7b28387538253b320321085b9b57385732173b5329871537187b082b0b27071402130b32097b591b5917580b3b57382738073b53275327032537132b0b370b270714071307320) = box20987_8_gram34_run32 :=
  run_from_eq row20987Orientation.signs 32 5 0x32b882b7b28387538253b320321085b9b57385732173b5329871537187b082b0b27071402130b32097b591b5917580b3b57382738073b53275327032537132b0b370b270714071307320 box20987_8_gram34_run0_eq (box20987_8_gram34_run32_eq)

def box20987_8_gram34 : Tree 12 := .close 37 0x32b882b7b28387538253b320321085b9b57385732173b5329871537187b082b0b27071402130b32097b591b5917580b3b57382738073b53275327032537132b0b370b270714071307320
private theorem box20987_8_gram34_checked : box20987_8_gram34.checkToFrom row20987Orientation.signs (fun _ => false) box20987_8_gram32_right = true :=
  Tree.checkToFrom_close_eq box20987_8_gram34_run (by decide +kernel)

def box20987_8_gram32 : Tree 12 := .split 13 0x703232b0b430b130b320b370b2707364703232b0b370b2707640 0 7 (117081323636196) box20987_8_gram33 box20987_8_gram34
private theorem box20987_8_gram32_checked : box20987_8_gram32.checkToFrom row20987Orientation.signs (fun _ => false) box20987_8_gram31_left = true :=
  Tree.checkToFrom_split_eq box20987_8_gram32_run box20987_8_gram32_left_eq box20987_8_gram32_right_eq box20987_8_gram33_checked box20987_8_gram34_checked

private def box20987_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_8_gram31_right.bind (run row20987Orientation.signs 17 0xb430b1302130b32073646072703232b0b370b2707640703232b0b32087b0b370b270))).map Grid.toRows)
private def box20987_8_gram35_run0 : Option (Grid 12) := box20987_8_gram35_run0Rows.map Grid.ofRows
private theorem box20987_8_gram35_run0_eq : (box20987_8_gram31_right.bind (run row20987Orientation.signs 17 0xb430b1302130b32073646072703232b0b370b2707640703232b0b32087b0b370b270)) = box20987_8_gram35_run0 := by decide +kernel

private theorem box20987_8_gram35_run : box20987_8_gram31_right.bind (run row20987Orientation.signs 17 0xb430b1302130b32073646072703232b0b370b2707640703232b0b32087b0b370b270) = box20987_8_gram35_run0 :=
  box20987_8_gram35_run0_eq

private def box20987_8_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_8_gram35_run0 0 0 0 7 (117345383924239) false).map Grid.toRows)
private def box20987_8_gram35_left : Option (Grid 12) := box20987_8_gram35_leftRows.map Grid.ofRows
private theorem box20987_8_gram35_left_eq : splitChild? row20987Orientation.signs box20987_8_gram35_run0 0 0 0 7 (117345383924239) false = box20987_8_gram35_left := by decide +kernel

private def box20987_8_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_8_gram35_run0 0 0 0 7 (117345383924239) true).map Grid.toRows)
private def box20987_8_gram35_right : Option (Grid 12) := box20987_8_gram35_rightRows.map Grid.ofRows
private theorem box20987_8_gram35_right_eq : splitChild? row20987Orientation.signs box20987_8_gram35_run0 0 0 0 7 (117345383924239) true = box20987_8_gram35_right := by decide +kernel

private def box20987_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_8_gram35_left.bind (run row20987Orientation.signs 32 0x84a6a485a58486738573845387b084b085b9a486736480738463864398b27532b5715471537187b084b082b076406340b1409275736480b380736072b5327532b470b370b270327076407340634071407130))).map Grid.toRows)
private def box20987_8_gram36_run0 : Option (Grid 12) := box20987_8_gram36_run0Rows.map Grid.ofRows
private theorem box20987_8_gram36_run0_eq : (box20987_8_gram35_left.bind (run row20987Orientation.signs 32 0x84a6a485a58486738573845387b084b085b9a486736480738463864398b27532b5715471537187b084b082b076406340b1409275736480b380736072b5327532b470b370b270327076407340634071407130)) = box20987_8_gram36_run0 := by decide +kernel

private def box20987_8_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_8_gram36_run0.bind (run row20987Orientation.signs 9 0x84a6a485a58486738573845387b084b085b9))).map Grid.toRows)
private def box20987_8_gram36_run32 : Option (Grid 12) := box20987_8_gram36_run32Rows.map Grid.ofRows
private theorem box20987_8_gram36_run32_eq : (box20987_8_gram36_run0.bind (run row20987Orientation.signs 9 0x84a6a485a58486738573845387b084b085b9)) = box20987_8_gram36_run32 := by decide +kernel

private theorem box20987_8_gram36_run : box20987_8_gram35_left.bind (run row20987Orientation.signs 41 0x84a6a485a58486738573845387b084b085b9a486736480738463864398b27532b5715471537187b084b082b076406340b1409275736480b380736072b5327532b470b370b270327076407340634071407130) = box20987_8_gram36_run32 :=
  run_from_eq row20987Orientation.signs 32 9 0x84a6a485a58486738573845387b084b085b9a486736480738463864398b27532b5715471537187b084b082b076406340b1409275736480b380736072b5327532b470b370b270327076407340634071407130 box20987_8_gram36_run0_eq (box20987_8_gram36_run32_eq)

def box20987_8_gram36 : Tree 12 := .close 41 0x84a6a485a58486738573845387b084b085b9a486736480738463864398b27532b5715471537187b084b082b076406340b1409275736480b380736072b5327532b470b370b270327076407340634071407130
private theorem box20987_8_gram36_checked : box20987_8_gram36.checkToFrom row20987Orientation.signs (fun _ => false) box20987_8_gram35_left = true :=
  Tree.checkToFrom_close_eq box20987_8_gram36_run (by decide +kernel)

private def box20987_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_8_gram35_right.bind (run row20987Orientation.signs 32 0xb385b375b583b5738573b3825382753287b153718251b2707140b320321085b98573827381732173b5327532703287b19871b571537187b0b370b2707140b1302130b320321097b591b59175817321738073b5327532703287b1b571b370b2707140b1302130b320321081732173703287b1b370b2703270714071307320))).map Grid.toRows)
private def box20987_8_gram37_run0 : Option (Grid 12) := box20987_8_gram37_run0Rows.map Grid.ofRows
private theorem box20987_8_gram37_run0_eq : (box20987_8_gram35_right.bind (run row20987Orientation.signs 32 0xb385b375b583b5738573b3825382753287b153718251b2707140b320321085b98573827381732173b5327532703287b19871b571537187b0b370b2707140b1302130b320321097b591b59175817321738073b5327532703287b1b571b370b2707140b1302130b320321081732173703287b1b370b2703270714071307320)) = box20987_8_gram37_run0 := by decide +kernel

private def box20987_8_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_8_gram37_run0.bind (run row20987Orientation.signs 31 0xb385b375b583b5738573b3825382753287b153718251b2707140b320321085b98573827381732173b5327532703287b19871b571537187b0b370b2707140))).map Grid.toRows)
private def box20987_8_gram37_run32 : Option (Grid 12) := box20987_8_gram37_run32Rows.map Grid.ofRows
private theorem box20987_8_gram37_run32_eq : (box20987_8_gram37_run0.bind (run row20987Orientation.signs 31 0xb385b375b583b5738573b3825382753287b153718251b2707140b320321085b98573827381732173b5327532703287b19871b571537187b0b370b2707140)) = box20987_8_gram37_run32 := by decide +kernel

private theorem box20987_8_gram37_run : box20987_8_gram35_right.bind (run row20987Orientation.signs 63 0xb385b375b583b5738573b3825382753287b153718251b2707140b320321085b98573827381732173b5327532703287b19871b571537187b0b370b2707140b1302130b320321097b591b59175817321738073b5327532703287b1b571b370b2707140b1302130b320321081732173703287b1b370b2703270714071307320) = box20987_8_gram37_run32 :=
  run_from_eq row20987Orientation.signs 32 31 0xb385b375b583b5738573b3825382753287b153718251b2707140b320321085b98573827381732173b5327532703287b19871b571537187b0b370b2707140b1302130b320321097b591b59175817321738073b5327532703287b1b571b370b2707140b1302130b320321081732173703287b1b370b2703270714071307320 box20987_8_gram37_run0_eq (box20987_8_gram37_run32_eq)

def box20987_8_gram37 : Tree 12 := .close 63 0xb385b375b583b5738573b3825382753287b153718251b2707140b320321085b98573827381732173b5327532703287b19871b571537187b0b370b2707140b1302130b320321097b591b59175817321738073b5327532703287b1b571b370b2707140b1302130b320321081732173703287b1b370b2703270714071307320
private theorem box20987_8_gram37_checked : box20987_8_gram37.checkToFrom row20987Orientation.signs (fun _ => false) box20987_8_gram35_right = true :=
  Tree.checkToFrom_close_eq box20987_8_gram37_run (by decide +kernel)

def box20987_8_gram35 : Tree 12 := .split 17 0xb430b1302130b32073646072703232b0b370b2707640703232b0b32087b0b370b270 0 7 (117345383924239) box20987_8_gram36 box20987_8_gram37
private theorem box20987_8_gram35_checked : box20987_8_gram35.checkToFrom row20987Orientation.signs (fun _ => false) box20987_8_gram31_right = true :=
  Tree.checkToFrom_split_eq box20987_8_gram35_run box20987_8_gram35_left_eq box20987_8_gram35_right_eq box20987_8_gram36_checked box20987_8_gram37_checked

def box20987_8_gram31 : Tree 12 := .split 0 0x0 0 11 (117660805562244) box20987_8_gram32 box20987_8_gram35
private theorem box20987_8_gram31_checked : box20987_8_gram31.checkToFrom row20987Orientation.signs (fun _ => false) box20987_8_gram29_right = true :=
  Tree.checkToFrom_split_eq box20987_8_gram31_run box20987_8_gram31_left_eq box20987_8_gram31_right_eq box20987_8_gram32_checked box20987_8_gram35_checked

def box20987_8_gram29 : Tree 12 := .split 0 0x0 0 7 (105063828678470) box20987_8_gram30 box20987_8_gram31
private theorem box20987_8_gram29_checked : box20987_8_gram29.checkToFrom row20987Orientation.signs (fun _ => false) box20987_8_gram19_right = true :=
  Tree.checkToFrom_split_eq box20987_8_gram29_run box20987_8_gram29_left_eq box20987_8_gram29_right_eq box20987_8_gram30_checked box20987_8_gram31_checked

def box20987_8_gram19 : Tree 12 := .split 0 0x0 0 11 (99770405414512) box20987_8_gram20 box20987_8_gram29
private theorem box20987_8_gram19_checked : box20987_8_gram19.checkToFrom row20987Orientation.signs (fun _ => false) box20987_8_gram17_right = true :=
  Tree.checkToFrom_split_eq box20987_8_gram19_run box20987_8_gram19_left_eq box20987_8_gram19_right_eq box20987_8_gram20_checked box20987_8_gram29_checked

def box20987_8_gram17 : Tree 12 := .split 0 0x0 0 7 (78893965651621) box20987_8_gram18 box20987_8_gram19
theorem box20987_8_gram17_checked : box20987_8_gram17.checkToFrom row20987Orientation.signs (fun _ => false) box20987_8_gram16_left = true :=
  Tree.checkToFrom_split_eq box20987_8_gram17_run box20987_8_gram17_left_eq box20987_8_gram17_right_eq box20987_8_gram18_checked box20987_8_gram19_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
