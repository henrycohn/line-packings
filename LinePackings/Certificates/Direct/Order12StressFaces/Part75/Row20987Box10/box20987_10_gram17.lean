module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box10.Bounds

/-! # Gram checks for row 20987 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box20987_10_gram17_run : box20987_10_gram16_left.bind (run row20987Orientation.signs 0 0x0) = box20987_10_gram16_left :=
  run_from_zero row20987Orientation.signs 0 box20987_10_gram16_left

private def box20987_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_10_gram16_left 0 0 0 7 (79498455709666) false).map Grid.toRows)
private def box20987_10_gram17_left : Option (Grid 12) := box20987_10_gram17_leftRows.map Grid.ofRows
private theorem box20987_10_gram17_left_eq : splitChild? row20987Orientation.signs box20987_10_gram16_left 0 0 0 7 (79498455709666) false = box20987_10_gram17_left := by decide +kernel

private def box20987_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_10_gram16_left 0 0 0 7 (79498455709666) true).map Grid.toRows)
private def box20987_10_gram17_right : Option (Grid 12) := box20987_10_gram17_rightRows.map Grid.ofRows
private theorem box20987_10_gram17_right_eq : splitChild? row20987Orientation.signs box20987_10_gram16_left 0 0 0 7 (79498455709666) true = box20987_10_gram17_right := by decide +kernel

private def box20987_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_10_gram17_left.bind (run row20987Orientation.signs 3 0x754154707130))).map Grid.toRows)
private def box20987_10_gram18_run0 : Option (Grid 12) := box20987_10_gram18_run0Rows.map Grid.ofRows
private theorem box20987_10_gram18_run0_eq : (box20987_10_gram17_left.bind (run row20987Orientation.signs 3 0x754154707130)) = box20987_10_gram18_run0 := by decide +kernel

private theorem box20987_10_gram18_run : box20987_10_gram17_left.bind (run row20987Orientation.signs 3 0x754154707130) = box20987_10_gram18_run0 :=
  box20987_10_gram18_run0_eq

def box20987_10_gram18 : Tree 12 := .close 3 0x754154707130
private theorem box20987_10_gram18_checked : box20987_10_gram18.checkToFrom row20987Orientation.signs (fun _ => false) box20987_10_gram17_left = true :=
  Tree.checkToFrom_close_eq box20987_10_gram18_run (by decide +kernel)

private def box20987_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_10_gram17_right.bind (run row20987Orientation.signs 2 0x73647640))).map Grid.toRows)
private def box20987_10_gram19_run0 : Option (Grid 12) := box20987_10_gram19_run0Rows.map Grid.ofRows
private theorem box20987_10_gram19_run0_eq : (box20987_10_gram17_right.bind (run row20987Orientation.signs 2 0x73647640)) = box20987_10_gram19_run0 := by decide +kernel

private theorem box20987_10_gram19_run : box20987_10_gram17_right.bind (run row20987Orientation.signs 2 0x73647640) = box20987_10_gram19_run0 :=
  box20987_10_gram19_run0_eq

private def box20987_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_10_gram19_run0 0 0 0 11 (102941589406372) false).map Grid.toRows)
private def box20987_10_gram19_left : Option (Grid 12) := box20987_10_gram19_leftRows.map Grid.ofRows
private theorem box20987_10_gram19_left_eq : splitChild? row20987Orientation.signs box20987_10_gram19_run0 0 0 0 11 (102941589406372) false = box20987_10_gram19_left := by decide +kernel

private def box20987_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_10_gram19_run0 0 0 0 11 (102941589406372) true).map Grid.toRows)
private def box20987_10_gram19_right : Option (Grid 12) := box20987_10_gram19_rightRows.map Grid.ofRows
private theorem box20987_10_gram19_right_eq : splitChild? row20987Orientation.signs box20987_10_gram19_run0 0 0 0 11 (102941589406372) true = box20987_10_gram19_right := by decide +kernel

private theorem box20987_10_gram20_run : box20987_10_gram19_left.bind (run row20987Orientation.signs 0 0x0) = box20987_10_gram19_left :=
  run_from_zero row20987Orientation.signs 0 box20987_10_gram19_left

private def box20987_10_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_10_gram19_left 0 0 0 7 (104948593364328) false).map Grid.toRows)
private def box20987_10_gram20_left : Option (Grid 12) := box20987_10_gram20_leftRows.map Grid.ofRows
private theorem box20987_10_gram20_left_eq : splitChild? row20987Orientation.signs box20987_10_gram19_left 0 0 0 7 (104948593364328) false = box20987_10_gram20_left := by decide +kernel

private def box20987_10_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_10_gram19_left 0 0 0 7 (104948593364328) true).map Grid.toRows)
private def box20987_10_gram20_right : Option (Grid 12) := box20987_10_gram20_rightRows.map Grid.ofRows
private theorem box20987_10_gram20_right_eq : splitChild? row20987Orientation.signs box20987_10_gram19_left 0 0 0 7 (104948593364328) true = box20987_10_gram20_right := by decide +kernel

private def box20987_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_10_gram20_left.bind (run row20987Orientation.signs 32 0xb084805480738453537187b084b0b4705470714085b9b4757354705480b380739871537187b0b540b340714097b591b5b4759175b574507473547154705480b380735371b4705470b370b5407540b340b140714050747354715470545041b47054707540b430b1305471537150717541b37071407130))).map Grid.toRows)
private def box20987_10_gram21_run0 : Option (Grid 12) := box20987_10_gram21_run0Rows.map Grid.ofRows
private theorem box20987_10_gram21_run0_eq : (box20987_10_gram20_left.bind (run row20987Orientation.signs 32 0xb084805480738453537187b084b0b4705470714085b9b4757354705480b380739871537187b0b540b340714097b591b5b4759175b574507473547154705480b380735371b4705470b370b5407540b340b140714050747354715470545041b47054707540b430b1305471537150717541b37071407130)) = box20987_10_gram21_run0 := by decide +kernel

private def box20987_10_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_10_gram21_run0.bind (run row20987Orientation.signs 27 0xb084805480738453537187b084b0b4705470714085b9b4757354705480b380739871537187b0b540b340714097b591b5b4759175b574))).map Grid.toRows)
private def box20987_10_gram21_run32 : Option (Grid 12) := box20987_10_gram21_run32Rows.map Grid.ofRows
private theorem box20987_10_gram21_run32_eq : (box20987_10_gram21_run0.bind (run row20987Orientation.signs 27 0xb084805480738453537187b084b0b4705470714085b9b4757354705480b380739871537187b0b540b340714097b591b5b4759175b574)) = box20987_10_gram21_run32 := by decide +kernel

private theorem box20987_10_gram21_run : box20987_10_gram20_left.bind (run row20987Orientation.signs 59 0xb084805480738453537187b084b0b4705470714085b9b4757354705480b380739871537187b0b540b340714097b591b5b4759175b574507473547154705480b380735371b4705470b370b5407540b340b140714050747354715470545041b47054707540b430b1305471537150717541b37071407130) = box20987_10_gram21_run32 :=
  run_from_eq row20987Orientation.signs 32 27 0xb084805480738453537187b084b0b4705470714085b9b4757354705480b380739871537187b0b540b340714097b591b5b4759175b574507473547154705480b380735371b4705470b370b5407540b340b140714050747354715470545041b47054707540b430b1305471537150717541b37071407130 box20987_10_gram21_run0_eq (box20987_10_gram21_run32_eq)

def box20987_10_gram21 : Tree 12 := .close 59 0xb084805480738453537187b084b0b4705470714085b9b4757354705480b380739871537187b0b540b340714097b591b5b4759175b574507473547154705480b380735371b4705470b370b5407540b340b140714050747354715470545041b47054707540b430b1305471537150717541b37071407130
private theorem box20987_10_gram21_checked : box20987_10_gram21.checkToFrom row20987Orientation.signs (fun _ => false) box20987_10_gram20_left = true :=
  Tree.checkToFrom_close_eq box20987_10_gram21_run (by decide +kernel)

private theorem box20987_10_gram22_run : box20987_10_gram20_right.bind (run row20987Orientation.signs 0 0x0) = box20987_10_gram20_right :=
  run_from_zero row20987Orientation.signs 0 box20987_10_gram20_right

private def box20987_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_10_gram20_right 0 0 0 11 (85456574621638) false).map Grid.toRows)
private def box20987_10_gram22_left : Option (Grid 12) := box20987_10_gram22_leftRows.map Grid.ofRows
private theorem box20987_10_gram22_left_eq : splitChild? row20987Orientation.signs box20987_10_gram20_right 0 0 0 11 (85456574621638) false = box20987_10_gram22_left := by decide +kernel

private def box20987_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_10_gram20_right 0 0 0 11 (85456574621638) true).map Grid.toRows)
private def box20987_10_gram22_right : Option (Grid 12) := box20987_10_gram22_rightRows.map Grid.ofRows
private theorem box20987_10_gram22_right_eq : splitChild? row20987Orientation.signs box20987_10_gram20_right 0 0 0 11 (85456574621638) true = box20987_10_gram22_right := by decide +kernel

private def box20987_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_10_gram22_left.bind (run row20987Orientation.signs 8 0x703232b0b370b270b1307032b340b430))).map Grid.toRows)
private def box20987_10_gram23_run0 : Option (Grid 12) := box20987_10_gram23_run0Rows.map Grid.ofRows
private theorem box20987_10_gram23_run0_eq : (box20987_10_gram22_left.bind (run row20987Orientation.signs 8 0x703232b0b370b270b1307032b340b430)) = box20987_10_gram23_run0 := by decide +kernel

private theorem box20987_10_gram23_run : box20987_10_gram22_left.bind (run row20987Orientation.signs 8 0x703232b0b370b270b1307032b340b430) = box20987_10_gram23_run0 :=
  box20987_10_gram23_run0_eq

private def box20987_10_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_10_gram23_run0 0 0 0 7 (115987588701439) false).map Grid.toRows)
private def box20987_10_gram23_left : Option (Grid 12) := box20987_10_gram23_leftRows.map Grid.ofRows
private theorem box20987_10_gram23_left_eq : splitChild? row20987Orientation.signs box20987_10_gram23_run0 0 0 0 7 (115987588701439) false = box20987_10_gram23_left := by decide +kernel

private def box20987_10_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_10_gram23_run0 0 0 0 7 (115987588701439) true).map Grid.toRows)
private def box20987_10_gram23_right : Option (Grid 12) := box20987_10_gram23_rightRows.map Grid.ofRows
private theorem box20987_10_gram23_right_eq : splitChild? row20987Orientation.signs box20987_10_gram23_run0 0 0 0 7 (115987588701439) true = box20987_10_gram23_right := by decide +kernel

private def box20987_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_10_gram23_left.bind (run row20987Orientation.signs 21 0x53b993b8937593b497b194b19871b13097b591b587b3b573b53275325371b470b370b270734071407130))).map Grid.toRows)
private def box20987_10_gram24_run0 : Option (Grid 12) := box20987_10_gram24_run0Rows.map Grid.ofRows
private theorem box20987_10_gram24_run0_eq : (box20987_10_gram23_left.bind (run row20987Orientation.signs 21 0x53b993b8937593b497b194b19871b13097b591b587b3b573b53275325371b470b370b270734071407130)) = box20987_10_gram24_run0 := by decide +kernel

private theorem box20987_10_gram24_run : box20987_10_gram23_left.bind (run row20987Orientation.signs 21 0x53b993b8937593b497b194b19871b13097b591b587b3b573b53275325371b470b370b270734071407130) = box20987_10_gram24_run0 :=
  box20987_10_gram24_run0_eq

def box20987_10_gram24 : Tree 12 := .close 21 0x53b993b8937593b497b194b19871b13097b591b587b3b573b53275325371b470b370b270734071407130
private theorem box20987_10_gram24_checked : box20987_10_gram24.checkToFrom row20987Orientation.signs (fun _ => false) box20987_10_gram23_left = true :=
  Tree.checkToFrom_close_eq box20987_10_gram24_run (by decide +kernel)

private def box20987_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_10_gram23_right.bind (run row20987Orientation.signs 32 0xa176a1b5ba95a795b195a19597b3b593a583b5739173ba63a392b38285327532537182b0b270764071406140a5b985b953b993b880b7b5979875937597b392b380b3a783a283ba638753925382536072b532753270328571537132b0b670b37076406340b32085b953b993b8b5979375927593b4b2736072b5327532703297b194b19871537132b0b27076407140b130b32097b591b5917587b3b57382736072b53275327032537132b0b470b370b2707640714071307320))).map Grid.toRows)
private def box20987_10_gram25_run0 : Option (Grid 12) := box20987_10_gram25_run0Rows.map Grid.ofRows
private theorem box20987_10_gram25_run0_eq : (box20987_10_gram23_right.bind (run row20987Orientation.signs 32 0xa176a1b5ba95a795b195a19597b3b593a583b5739173ba63a392b38285327532537182b0b270764071406140a5b985b953b993b880b7b5979875937597b392b380b3a783a283ba638753925382536072b532753270328571537132b0b670b37076406340b32085b953b993b8b5979375927593b4b2736072b5327532703297b194b19871537132b0b27076407140b130b32097b591b5917587b3b57382736072b53275327032537132b0b470b370b2707640714071307320)) = box20987_10_gram25_run0 := by decide +kernel

private def box20987_10_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_10_gram25_run0.bind (run row20987Orientation.signs 32 0xa176a1b5ba95a795b195a19597b3b593a583b5739173ba63a392b38285327532537182b0b270764071406140a5b985b953b993b880b7b5979875937597b392b380b3a783a283ba638753925382536072b532753270328571537132b0b670b37076406340b32085b953b993b8b5979375927593b4b2736072))).map Grid.toRows)
private def box20987_10_gram25_run32 : Option (Grid 12) := box20987_10_gram25_run32Rows.map Grid.ofRows
private theorem box20987_10_gram25_run32_eq : (box20987_10_gram25_run0.bind (run row20987Orientation.signs 32 0xa176a1b5ba95a795b195a19597b3b593a583b5739173ba63a392b38285327532537182b0b270764071406140a5b985b953b993b880b7b5979875937597b392b380b3a783a283ba638753925382536072b532753270328571537132b0b670b37076406340b32085b953b993b8b5979375927593b4b2736072)) = box20987_10_gram25_run32 := by decide +kernel

private def box20987_10_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_10_gram25_run32.bind (run row20987Orientation.signs 28 0xa176a1b5ba95a795b195a19597b3b593a583b5739173ba63a392b38285327532537182b0b270764071406140a5b985b953b993b880b7b597))).map Grid.toRows)
private def box20987_10_gram25_run64 : Option (Grid 12) := box20987_10_gram25_run64Rows.map Grid.ofRows
private theorem box20987_10_gram25_run64_eq : (box20987_10_gram25_run32.bind (run row20987Orientation.signs 28 0xa176a1b5ba95a795b195a19597b3b593a583b5739173ba63a392b38285327532537182b0b270764071406140a5b985b953b993b880b7b597)) = box20987_10_gram25_run64 := by decide +kernel

private theorem box20987_10_gram25_run : box20987_10_gram23_right.bind (run row20987Orientation.signs 92 0xa176a1b5ba95a795b195a19597b3b593a583b5739173ba63a392b38285327532537182b0b270764071406140a5b985b953b993b880b7b5979875937597b392b380b3a783a283ba638753925382536072b532753270328571537132b0b670b37076406340b32085b953b993b8b5979375927593b4b2736072b5327532703297b194b19871537132b0b27076407140b130b32097b591b5917587b3b57382736072b53275327032537132b0b470b370b2707640714071307320) = box20987_10_gram25_run64 :=
  run_from_eq row20987Orientation.signs 32 60 0xa176a1b5ba95a795b195a19597b3b593a583b5739173ba63a392b38285327532537182b0b270764071406140a5b985b953b993b880b7b5979875937597b392b380b3a783a283ba638753925382536072b532753270328571537132b0b670b37076406340b32085b953b993b8b5979375927593b4b2736072b5327532703297b194b19871537132b0b27076407140b130b32097b591b5917587b3b57382736072b53275327032537132b0b470b370b2707640714071307320 box20987_10_gram25_run0_eq (run_from_eq row20987Orientation.signs 32 28 0xa176a1b5ba95a795b195a19597b3b593a583b5739173ba63a392b38285327532537182b0b270764071406140a5b985b953b993b880b7b5979875937597b392b380b3a783a283ba638753925382536072b532753270328571537132b0b670b37076406340b32085b953b993b8b5979375927593b4b2736072 box20987_10_gram25_run32_eq (box20987_10_gram25_run64_eq))

def box20987_10_gram25 : Tree 12 := .close 92 0xa176a1b5ba95a795b195a19597b3b593a583b5739173ba63a392b38285327532537182b0b270764071406140a5b985b953b993b880b7b5979875937597b392b380b3a783a283ba638753925382536072b532753270328571537132b0b670b37076406340b32085b953b993b8b5979375927593b4b2736072b5327532703297b194b19871537132b0b27076407140b130b32097b591b5917587b3b57382736072b53275327032537132b0b470b370b2707640714071307320
private theorem box20987_10_gram25_checked : box20987_10_gram25.checkToFrom row20987Orientation.signs (fun _ => false) box20987_10_gram23_right = true :=
  Tree.checkToFrom_close_eq box20987_10_gram25_run (by decide +kernel)

def box20987_10_gram23 : Tree 12 := .split 8 0x703232b0b370b270b1307032b340b430 0 7 (115987588701439) box20987_10_gram24 box20987_10_gram25
private theorem box20987_10_gram23_checked : box20987_10_gram23.checkToFrom row20987Orientation.signs (fun _ => false) box20987_10_gram22_left = true :=
  Tree.checkToFrom_split_eq box20987_10_gram23_run box20987_10_gram23_left_eq box20987_10_gram23_right_eq box20987_10_gram24_checked box20987_10_gram25_checked

private def box20987_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_10_gram22_right.bind (run row20987Orientation.signs 10 0x703232b0b370b270b430b130703232b0b370b270))).map Grid.toRows)
private def box20987_10_gram26_run0 : Option (Grid 12) := box20987_10_gram26_run0Rows.map Grid.ofRows
private theorem box20987_10_gram26_run0_eq : (box20987_10_gram22_right.bind (run row20987Orientation.signs 10 0x703232b0b370b270b430b130703232b0b370b270)) = box20987_10_gram26_run0 := by decide +kernel

private theorem box20987_10_gram26_run : box20987_10_gram22_right.bind (run row20987Orientation.signs 10 0x703232b0b370b270b430b130703232b0b370b270) = box20987_10_gram26_run0 :=
  box20987_10_gram26_run0_eq

private def box20987_10_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_10_gram26_run0 0 0 0 7 (116113156743422) false).map Grid.toRows)
private def box20987_10_gram26_left : Option (Grid 12) := box20987_10_gram26_leftRows.map Grid.ofRows
private theorem box20987_10_gram26_left_eq : splitChild? row20987Orientation.signs box20987_10_gram26_run0 0 0 0 7 (116113156743422) false = box20987_10_gram26_left := by decide +kernel

private def box20987_10_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_10_gram26_run0 0 0 0 7 (116113156743422) true).map Grid.toRows)
private def box20987_10_gram26_right : Option (Grid 12) := box20987_10_gram26_rightRows.map Grid.ofRows
private theorem box20987_10_gram26_right_eq : splitChild? row20987Orientation.signs box20987_10_gram26_run0 0 0 0 7 (116113156743422) true = box20987_10_gram26_right := by decide +kernel

private def box20987_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_10_gram26_left.bind (run row20987Orientation.signs 24 0xb2838273825385b99871857187b0b34097b591b5917580b3b5738273b5327532537132b0b470b370b270734071407130))).map Grid.toRows)
private def box20987_10_gram27_run0 : Option (Grid 12) := box20987_10_gram27_run0Rows.map Grid.ofRows
private theorem box20987_10_gram27_run0_eq : (box20987_10_gram26_left.bind (run row20987Orientation.signs 24 0xb2838273825385b99871857187b0b34097b591b5917580b3b5738273b5327532537132b0b470b370b270734071407130)) = box20987_10_gram27_run0 := by decide +kernel

private theorem box20987_10_gram27_run : box20987_10_gram26_left.bind (run row20987Orientation.signs 24 0xb2838273825385b99871857187b0b34097b591b5917580b3b5738273b5327532537132b0b470b370b270734071407130) = box20987_10_gram27_run0 :=
  box20987_10_gram27_run0_eq

def box20987_10_gram27 : Tree 12 := .close 24 0xb2838273825385b99871857187b0b34097b591b5917580b3b5738273b5327532537132b0b470b370b270734071407130
private theorem box20987_10_gram27_checked : box20987_10_gram27.checkToFrom row20987Orientation.signs (fun _ => false) box20987_10_gram26_left = true :=
  Tree.checkToFrom_close_eq box20987_10_gram27_run (by decide +kernel)

private def box20987_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_10_gram26_right.bind (run row20987Orientation.signs 32 0x329592b3b2939253b38293715371825182b0b32085b993b893b691b580b3b573b532753297b196b198718571537132b0b670b370b27063407140b130b32097b591b5917587b3b5738273217380736072b53275327032537132b0b370b2707640714071307320))).map Grid.toRows)
private def box20987_10_gram28_run0 : Option (Grid 12) := box20987_10_gram28_run0Rows.map Grid.ofRows
private theorem box20987_10_gram28_run0_eq : (box20987_10_gram26_right.bind (run row20987Orientation.signs 32 0x329592b3b2939253b38293715371825182b0b32085b993b893b691b580b3b573b532753297b196b198718571537132b0b670b370b27063407140b130b32097b591b5917587b3b5738273217380736072b53275327032537132b0b370b2707640714071307320)) = box20987_10_gram28_run0 := by decide +kernel

private def box20987_10_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_10_gram28_run0.bind (run row20987Orientation.signs 19 0x329592b3b2939253b38293715371825182b0b32085b993b893b691b580b3b573b532753297b1))).map Grid.toRows)
private def box20987_10_gram28_run32 : Option (Grid 12) := box20987_10_gram28_run32Rows.map Grid.ofRows
private theorem box20987_10_gram28_run32_eq : (box20987_10_gram28_run0.bind (run row20987Orientation.signs 19 0x329592b3b2939253b38293715371825182b0b32085b993b893b691b580b3b573b532753297b1)) = box20987_10_gram28_run32 := by decide +kernel

private theorem box20987_10_gram28_run : box20987_10_gram26_right.bind (run row20987Orientation.signs 51 0x329592b3b2939253b38293715371825182b0b32085b993b893b691b580b3b573b532753297b196b198718571537132b0b670b370b27063407140b130b32097b591b5917587b3b5738273217380736072b53275327032537132b0b370b2707640714071307320) = box20987_10_gram28_run32 :=
  run_from_eq row20987Orientation.signs 32 19 0x329592b3b2939253b38293715371825182b0b32085b993b893b691b580b3b573b532753297b196b198718571537132b0b670b370b27063407140b130b32097b591b5917587b3b5738273217380736072b53275327032537132b0b370b2707640714071307320 box20987_10_gram28_run0_eq (box20987_10_gram28_run32_eq)

def box20987_10_gram28 : Tree 12 := .close 51 0x329592b3b2939253b38293715371825182b0b32085b993b893b691b580b3b573b532753297b196b198718571537132b0b670b370b27063407140b130b32097b591b5917587b3b5738273217380736072b53275327032537132b0b370b2707640714071307320
private theorem box20987_10_gram28_checked : box20987_10_gram28.checkToFrom row20987Orientation.signs (fun _ => false) box20987_10_gram26_right = true :=
  Tree.checkToFrom_close_eq box20987_10_gram28_run (by decide +kernel)

def box20987_10_gram26 : Tree 12 := .split 10 0x703232b0b370b270b430b130703232b0b370b270 0 7 (116113156743422) box20987_10_gram27 box20987_10_gram28
private theorem box20987_10_gram26_checked : box20987_10_gram26.checkToFrom row20987Orientation.signs (fun _ => false) box20987_10_gram22_right = true :=
  Tree.checkToFrom_split_eq box20987_10_gram26_run box20987_10_gram26_left_eq box20987_10_gram26_right_eq box20987_10_gram27_checked box20987_10_gram28_checked

def box20987_10_gram22 : Tree 12 := .split 0 0x0 0 11 (85456574621638) box20987_10_gram23 box20987_10_gram26
private theorem box20987_10_gram22_checked : box20987_10_gram22.checkToFrom row20987Orientation.signs (fun _ => false) box20987_10_gram20_right = true :=
  Tree.checkToFrom_split_eq box20987_10_gram22_run box20987_10_gram22_left_eq box20987_10_gram22_right_eq box20987_10_gram23_checked box20987_10_gram26_checked

def box20987_10_gram20 : Tree 12 := .split 0 0x0 0 7 (104948593364328) box20987_10_gram21 box20987_10_gram22
private theorem box20987_10_gram20_checked : box20987_10_gram20.checkToFrom row20987Orientation.signs (fun _ => false) box20987_10_gram19_left = true :=
  Tree.checkToFrom_split_eq box20987_10_gram20_run box20987_10_gram20_left_eq box20987_10_gram20_right_eq box20987_10_gram21_checked box20987_10_gram22_checked

private theorem box20987_10_gram29_run : box20987_10_gram19_right.bind (run row20987Orientation.signs 0 0x0) = box20987_10_gram19_right :=
  run_from_zero row20987Orientation.signs 0 box20987_10_gram19_right

private def box20987_10_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_10_gram19_right 0 0 0 7 (104948593364328) false).map Grid.toRows)
private def box20987_10_gram29_left : Option (Grid 12) := box20987_10_gram29_leftRows.map Grid.ofRows
private theorem box20987_10_gram29_left_eq : splitChild? row20987Orientation.signs box20987_10_gram19_right 0 0 0 7 (104948593364328) false = box20987_10_gram29_left := by decide +kernel

private def box20987_10_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_10_gram19_right 0 0 0 7 (104948593364328) true).map Grid.toRows)
private def box20987_10_gram29_right : Option (Grid 12) := box20987_10_gram29_rightRows.map Grid.ofRows
private theorem box20987_10_gram29_right_eq : splitChild? row20987Orientation.signs box20987_10_gram19_right 0 0 0 7 (104948593364328) true = box20987_10_gram29_right := by decide +kernel

private def box20987_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_10_gram29_left.bind (run row20987Orientation.signs 32 0x84a6a485a5848673857384536372537187b084b0b47032707640634085a6a486657473648673807384636543637260726052537187b084b0764063407140657473647154705480736543637260726052537187b05470327076406340657450747354705480736543605287b1537187b05470764075406340b14071406574507473547154705465436052534150416570b4705470764075406340b430b130541065745074807360525471507175416570b3707640734071407130))).map Grid.toRows)
private def box20987_10_gram30_run0 : Option (Grid 12) := box20987_10_gram30_run0Rows.map Grid.ofRows
private theorem box20987_10_gram30_run0_eq : (box20987_10_gram29_left.bind (run row20987Orientation.signs 32 0x84a6a485a5848673857384536372537187b084b0b47032707640634085a6a486657473648673807384636543637260726052537187b084b0764063407140657473647154705480736543637260726052537187b05470327076406340657450747354705480736543605287b1537187b05470764075406340b14071406574507473547154705465436052534150416570b4705470764075406340b430b130541065745074807360525471507175416570b3707640734071407130)) = box20987_10_gram30_run0 := by decide +kernel

private def box20987_10_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_10_gram30_run0.bind (run row20987Orientation.signs 32 0x84a6a485a5848673857384536372537187b084b0b47032707640634085a6a486657473648673807384636543637260726052537187b084b0764063407140657473647154705480736543637260726052537187b05470327076406340657450747354705480736543605287b1537187b05470764075406340b140))).map Grid.toRows)
private def box20987_10_gram30_run32 : Option (Grid 12) := box20987_10_gram30_run32Rows.map Grid.ofRows
private theorem box20987_10_gram30_run32_eq : (box20987_10_gram30_run0.bind (run row20987Orientation.signs 32 0x84a6a485a5848673857384536372537187b084b0b47032707640634085a6a486657473648673807384636543637260726052537187b084b0764063407140657473647154705480736543637260726052537187b05470327076406340657450747354705480736543605287b1537187b05470764075406340b140)) = box20987_10_gram30_run32 := by decide +kernel

private def box20987_10_gram30_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_10_gram30_run32.bind (run row20987Orientation.signs 29 0x84a6a485a5848673857384536372537187b084b0b47032707640634085a6a486657473648673807384636543637260726052537187b084b07640))).map Grid.toRows)
private def box20987_10_gram30_run64 : Option (Grid 12) := box20987_10_gram30_run64Rows.map Grid.ofRows
private theorem box20987_10_gram30_run64_eq : (box20987_10_gram30_run32.bind (run row20987Orientation.signs 29 0x84a6a485a5848673857384536372537187b084b0b47032707640634085a6a486657473648673807384636543637260726052537187b084b07640)) = box20987_10_gram30_run64 := by decide +kernel

private theorem box20987_10_gram30_run : box20987_10_gram29_left.bind (run row20987Orientation.signs 93 0x84a6a485a5848673857384536372537187b084b0b47032707640634085a6a486657473648673807384636543637260726052537187b084b0764063407140657473647154705480736543637260726052537187b05470327076406340657450747354705480736543605287b1537187b05470764075406340b14071406574507473547154705465436052534150416570b4705470764075406340b430b130541065745074807360525471507175416570b3707640734071407130) = box20987_10_gram30_run64 :=
  run_from_eq row20987Orientation.signs 32 61 0x84a6a485a5848673857384536372537187b084b0b47032707640634085a6a486657473648673807384636543637260726052537187b084b0764063407140657473647154705480736543637260726052537187b05470327076406340657450747354705480736543605287b1537187b05470764075406340b14071406574507473547154705465436052534150416570b4705470764075406340b430b130541065745074807360525471507175416570b3707640734071407130 box20987_10_gram30_run0_eq (run_from_eq row20987Orientation.signs 32 29 0x84a6a485a5848673857384536372537187b084b0b47032707640634085a6a486657473648673807384636543637260726052537187b084b0764063407140657473647154705480736543637260726052537187b05470327076406340657450747354705480736543605287b1537187b05470764075406340b140 box20987_10_gram30_run32_eq (box20987_10_gram30_run64_eq))

def box20987_10_gram30 : Tree 12 := .close 93 0x84a6a485a5848673857384536372537187b084b0b47032707640634085a6a486657473648673807384636543637260726052537187b084b0764063407140657473647154705480736543637260726052537187b05470327076406340657450747354705480736543605287b1537187b05470764075406340b14071406574507473547154705465436052534150416570b4705470764075406340b430b130541065745074807360525471507175416570b3707640734071407130
private theorem box20987_10_gram30_checked : box20987_10_gram30.checkToFrom row20987Orientation.signs (fun _ => false) box20987_10_gram29_left = true :=
  Tree.checkToFrom_close_eq box20987_10_gram30_run (by decide +kernel)

private def box20987_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_10_gram29_right.bind (run row20987Orientation.signs 2 0x60727640))).map Grid.toRows)
private def box20987_10_gram31_run0 : Option (Grid 12) := box20987_10_gram31_run0Rows.map Grid.ofRows
private theorem box20987_10_gram31_run0_eq : (box20987_10_gram29_right.bind (run row20987Orientation.signs 2 0x60727640)) = box20987_10_gram31_run0 := by decide +kernel

private theorem box20987_10_gram31_run : box20987_10_gram29_right.bind (run row20987Orientation.signs 2 0x60727640) = box20987_10_gram31_run0 :=
  box20987_10_gram31_run0_eq

private def box20987_10_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_10_gram31_run0 0 0 0 11 (120426604191105) false).map Grid.toRows)
private def box20987_10_gram31_left : Option (Grid 12) := box20987_10_gram31_leftRows.map Grid.ofRows
private theorem box20987_10_gram31_left_eq : splitChild? row20987Orientation.signs box20987_10_gram31_run0 0 0 0 11 (120426604191105) false = box20987_10_gram31_left := by decide +kernel

private def box20987_10_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_10_gram31_run0 0 0 0 11 (120426604191105) true).map Grid.toRows)
private def box20987_10_gram31_right : Option (Grid 12) := box20987_10_gram31_rightRows.map Grid.ofRows
private theorem box20987_10_gram31_right_eq : splitChild? row20987Orientation.signs box20987_10_gram31_run0 0 0 0 11 (120426604191105) true = box20987_10_gram31_right := by decide +kernel

private def box20987_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_10_gram31_left.bind (run row20987Orientation.signs 11 0xb430b320703232b0b370b270b320703232b0b370b270))).map Grid.toRows)
private def box20987_10_gram32_run0 : Option (Grid 12) := box20987_10_gram32_run0Rows.map Grid.ofRows
private theorem box20987_10_gram32_run0_eq : (box20987_10_gram31_left.bind (run row20987Orientation.signs 11 0xb430b320703232b0b370b270b320703232b0b370b270)) = box20987_10_gram32_run0 := by decide +kernel

private theorem box20987_10_gram32_run : box20987_10_gram31_left.bind (run row20987Orientation.signs 11 0xb430b320703232b0b370b270b320703232b0b370b270) = box20987_10_gram32_run0 :=
  box20987_10_gram32_run0_eq

private def box20987_10_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_10_gram32_run0 0 0 0 7 (116351107253739) false).map Grid.toRows)
private def box20987_10_gram32_left : Option (Grid 12) := box20987_10_gram32_leftRows.map Grid.ofRows
private theorem box20987_10_gram32_left_eq : splitChild? row20987Orientation.signs box20987_10_gram32_run0 0 0 0 7 (116351107253739) false = box20987_10_gram32_left := by decide +kernel

private def box20987_10_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_10_gram32_run0 0 0 0 7 (116351107253739) true).map Grid.toRows)
private def box20987_10_gram32_right : Option (Grid 12) := box20987_10_gram32_rightRows.map Grid.ofRows
private theorem box20987_10_gram32_right_eq : splitChild? row20987Orientation.signs box20987_10_gram32_run0 0 0 0 7 (116351107253739) true = box20987_10_gram32_right := by decide +kernel

private def box20987_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_10_gram32_left.bind (run row20987Orientation.signs 32 0xb1959185b17591759854b583857394738173975387538453753294b187b084b0327085b993b891b5736480739871b5715471537187b07640b13093b797b591b59175736480b3b57381736072b5327532537187b07640b3406340b14080b380736072b470b370b27032707640734071407130))).map Grid.toRows)
private def box20987_10_gram33_run0 : Option (Grid 12) := box20987_10_gram33_run0Rows.map Grid.ofRows
private theorem box20987_10_gram33_run0_eq : (box20987_10_gram32_left.bind (run row20987Orientation.signs 32 0xb1959185b17591759854b583857394738173975387538453753294b187b084b0327085b993b891b5736480739871b5715471537187b07640b13093b797b591b59175736480b3b57381736072b5327532537187b07640b3406340b14080b380736072b470b370b27032707640734071407130)) = box20987_10_gram33_run0 := by decide +kernel

private def box20987_10_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_10_gram33_run0.bind (run row20987Orientation.signs 25 0xb1959185b17591759854b583857394738173975387538453753294b187b084b0327085b993b891b5736480739871b5715471))).map Grid.toRows)
private def box20987_10_gram33_run32 : Option (Grid 12) := box20987_10_gram33_run32Rows.map Grid.ofRows
private theorem box20987_10_gram33_run32_eq : (box20987_10_gram33_run0.bind (run row20987Orientation.signs 25 0xb1959185b17591759854b583857394738173975387538453753294b187b084b0327085b993b891b5736480739871b5715471)) = box20987_10_gram33_run32 := by decide +kernel

private theorem box20987_10_gram33_run : box20987_10_gram32_left.bind (run row20987Orientation.signs 57 0xb1959185b17591759854b583857394738173975387538453753294b187b084b0327085b993b891b5736480739871b5715471537187b07640b13093b797b591b59175736480b3b57381736072b5327532537187b07640b3406340b14080b380736072b470b370b27032707640734071407130) = box20987_10_gram33_run32 :=
  run_from_eq row20987Orientation.signs 32 25 0xb1959185b17591759854b583857394738173975387538453753294b187b084b0327085b993b891b5736480739871b5715471537187b07640b13093b797b591b59175736480b3b57381736072b5327532537187b07640b3406340b14080b380736072b470b370b27032707640734071407130 box20987_10_gram33_run0_eq (box20987_10_gram33_run32_eq)

def box20987_10_gram33 : Tree 12 := .close 57 0xb1959185b17591759854b583857394738173975387538453753294b187b084b0327085b993b891b5736480739871b5715471537187b07640b13093b797b591b59175736480b3b57381736072b5327532537187b07640b3406340b14080b380736072b470b370b27032707640734071407130
private theorem box20987_10_gram33_checked : box20987_10_gram33.checkToFrom row20987Orientation.signs (fun _ => false) box20987_10_gram32_left = true :=
  Tree.checkToFrom_close_eq box20987_10_gram33_run (by decide +kernel)

private def box20987_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_10_gram32_right.bind (run row20987Orientation.signs 32 0x32b882b7b2838753825375325371b2707140b320321085b9b57385732173b532753270329871537187b0b27071402130b320321097b591b5917580b3b57381732173b53275327032537187b082b032b0b370b2707140b1302130b32080b382738073703232b0b370b27071307320))).map Grid.toRows)
private def box20987_10_gram34_run0 : Option (Grid 12) := box20987_10_gram34_run0Rows.map Grid.ofRows
private theorem box20987_10_gram34_run0_eq : (box20987_10_gram32_right.bind (run row20987Orientation.signs 32 0x32b882b7b2838753825375325371b2707140b320321085b9b57385732173b532753270329871537187b0b27071402130b320321097b591b5917580b3b57381732173b53275327032537187b082b032b0b370b2707140b1302130b32080b382738073703232b0b370b27071307320)) = box20987_10_gram34_run0 := by decide +kernel

private def box20987_10_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_10_gram34_run0.bind (run row20987Orientation.signs 23 0x32b882b7b2838753825375325371b2707140b320321085b9b57385732173b532753270329871537187b0b2707140))).map Grid.toRows)
private def box20987_10_gram34_run32 : Option (Grid 12) := box20987_10_gram34_run32Rows.map Grid.ofRows
private theorem box20987_10_gram34_run32_eq : (box20987_10_gram34_run0.bind (run row20987Orientation.signs 23 0x32b882b7b2838753825375325371b2707140b320321085b9b57385732173b532753270329871537187b0b2707140)) = box20987_10_gram34_run32 := by decide +kernel

private theorem box20987_10_gram34_run : box20987_10_gram32_right.bind (run row20987Orientation.signs 55 0x32b882b7b2838753825375325371b2707140b320321085b9b57385732173b532753270329871537187b0b27071402130b320321097b591b5917580b3b57381732173b53275327032537187b082b032b0b370b2707140b1302130b32080b382738073703232b0b370b27071307320) = box20987_10_gram34_run32 :=
  run_from_eq row20987Orientation.signs 32 23 0x32b882b7b2838753825375325371b2707140b320321085b9b57385732173b532753270329871537187b0b27071402130b320321097b591b5917580b3b57381732173b53275327032537187b082b032b0b370b2707140b1302130b32080b382738073703232b0b370b27071307320 box20987_10_gram34_run0_eq (box20987_10_gram34_run32_eq)

def box20987_10_gram34 : Tree 12 := .close 55 0x32b882b7b2838753825375325371b2707140b320321085b9b57385732173b532753270329871537187b0b27071402130b320321097b591b5917580b3b57381732173b53275327032537187b082b032b0b370b2707140b1302130b32080b382738073703232b0b370b27071307320
private theorem box20987_10_gram34_checked : box20987_10_gram34.checkToFrom row20987Orientation.signs (fun _ => false) box20987_10_gram32_right = true :=
  Tree.checkToFrom_close_eq box20987_10_gram34_run (by decide +kernel)

def box20987_10_gram32 : Tree 12 := .split 11 0xb430b320703232b0b370b270b320703232b0b370b270 0 7 (116351107253739) box20987_10_gram33 box20987_10_gram34
private theorem box20987_10_gram32_checked : box20987_10_gram32.checkToFrom row20987Orientation.signs (fun _ => false) box20987_10_gram31_left = true :=
  Tree.checkToFrom_split_eq box20987_10_gram32_run box20987_10_gram32_left_eq box20987_10_gram32_right_eq box20987_10_gram33_checked box20987_10_gram34_checked

private def box20987_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_10_gram31_right.bind (run row20987Orientation.signs 17 0x7032423132b0b270b1302130b320703232b0b370b270b320703287b032b0b370b270))).map Grid.toRows)
private def box20987_10_gram35_run0 : Option (Grid 12) := box20987_10_gram35_run0Rows.map Grid.ofRows
private theorem box20987_10_gram35_run0_eq : (box20987_10_gram31_right.bind (run row20987Orientation.signs 17 0x7032423132b0b270b1302130b320703232b0b370b270b320703287b032b0b370b270)) = box20987_10_gram35_run0 := by decide +kernel

private theorem box20987_10_gram35_run : box20987_10_gram31_right.bind (run row20987Orientation.signs 17 0x7032423132b0b270b1302130b320703232b0b370b270b320703287b032b0b370b270) = box20987_10_gram35_run0 :=
  box20987_10_gram35_run0_eq

private def box20987_10_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_10_gram35_run0 0 0 0 7 (116621501169919) false).map Grid.toRows)
private def box20987_10_gram35_left : Option (Grid 12) := box20987_10_gram35_leftRows.map Grid.ofRows
private theorem box20987_10_gram35_left_eq : splitChild? row20987Orientation.signs box20987_10_gram35_run0 0 0 0 7 (116621501169919) false = box20987_10_gram35_left := by decide +kernel

private def box20987_10_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_10_gram35_run0 0 0 0 7 (116621501169919) true).map Grid.toRows)
private def box20987_10_gram35_right : Option (Grid 12) := box20987_10_gram35_rightRows.map Grid.ofRows
private theorem box20987_10_gram35_right_eq : splitChild? row20987Orientation.signs box20987_10_gram35_run0 0 0 0 7 (116621501169919) true = box20987_10_gram35_right := by decide +kernel

private def box20987_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_10_gram35_left.bind (run row20987Orientation.signs 32 0x605165a861a8a58781a6a1959175a584657486738573817397538453a762753287b084b085b993b893b7b387a48691b5a28473648673827380738463b5329871b5715471537187b084b032707640b3406340b1406140b387a48697b591b59175736486738173807384636072b5327532b571537187b086b084b0b670b47076406340b430b13080b380736072b370b270427032707640734071407130))).map Grid.toRows)
private def box20987_10_gram36_run0 : Option (Grid 12) := box20987_10_gram36_run0Rows.map Grid.ofRows
private theorem box20987_10_gram36_run0_eq : (box20987_10_gram35_left.bind (run row20987Orientation.signs 32 0x605165a861a8a58781a6a1959175a584657486738573817397538453a762753287b084b085b993b893b7b387a48691b5a28473648673827380738463b5329871b5715471537187b084b032707640b3406340b1406140b387a48697b591b59175736486738173807384636072b5327532b571537187b086b084b0b670b47076406340b430b13080b380736072b370b270427032707640734071407130)) = box20987_10_gram36_run0 := by decide +kernel

private def box20987_10_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_10_gram36_run0.bind (run row20987Orientation.signs 32 0x605165a861a8a58781a6a1959175a584657486738573817397538453a762753287b084b085b993b893b7b387a48691b5a28473648673827380738463b5329871b5715471537187b084b032707640b3406340b1406140b387a48697b5))).map Grid.toRows)
private def box20987_10_gram36_run32 : Option (Grid 12) := box20987_10_gram36_run32Rows.map Grid.ofRows
private theorem box20987_10_gram36_run32_eq : (box20987_10_gram36_run0.bind (run row20987Orientation.signs 32 0x605165a861a8a58781a6a1959175a584657486738573817397538453a762753287b084b085b993b893b7b387a48691b5a28473648673827380738463b5329871b5715471537187b084b032707640b3406340b1406140b387a48697b5)) = box20987_10_gram36_run32 := by decide +kernel

private def box20987_10_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_10_gram36_run32.bind (run row20987Orientation.signs 14 0x605165a861a8a58781a6a1959175a584657486738573817397538453))).map Grid.toRows)
private def box20987_10_gram36_run64 : Option (Grid 12) := box20987_10_gram36_run64Rows.map Grid.ofRows
private theorem box20987_10_gram36_run64_eq : (box20987_10_gram36_run32.bind (run row20987Orientation.signs 14 0x605165a861a8a58781a6a1959175a584657486738573817397538453)) = box20987_10_gram36_run64 := by decide +kernel

private theorem box20987_10_gram36_run : box20987_10_gram35_left.bind (run row20987Orientation.signs 78 0x605165a861a8a58781a6a1959175a584657486738573817397538453a762753287b084b085b993b893b7b387a48691b5a28473648673827380738463b5329871b5715471537187b084b032707640b3406340b1406140b387a48697b591b59175736486738173807384636072b5327532b571537187b086b084b0b670b47076406340b430b13080b380736072b370b270427032707640734071407130) = box20987_10_gram36_run64 :=
  run_from_eq row20987Orientation.signs 32 46 0x605165a861a8a58781a6a1959175a584657486738573817397538453a762753287b084b085b993b893b7b387a48691b5a28473648673827380738463b5329871b5715471537187b084b032707640b3406340b1406140b387a48697b591b59175736486738173807384636072b5327532b571537187b086b084b0b670b47076406340b430b13080b380736072b370b270427032707640734071407130 box20987_10_gram36_run0_eq (run_from_eq row20987Orientation.signs 32 14 0x605165a861a8a58781a6a1959175a584657486738573817397538453a762753287b084b085b993b893b7b387a48691b5a28473648673827380738463b5329871b5715471537187b084b032707640b3406340b1406140b387a48697b5 box20987_10_gram36_run32_eq (box20987_10_gram36_run64_eq))

def box20987_10_gram36 : Tree 12 := .close 78 0x605165a861a8a58781a6a1959175a584657486738573817397538453a762753287b084b085b993b893b7b387a48691b5a28473648673827380738463b5329871b5715471537187b084b032707640b3406340b1406140b387a48697b591b59175736486738173807384636072b5327532b571537187b086b084b0b670b47076406340b430b13080b380736072b370b270427032707640734071407130
private theorem box20987_10_gram36_checked : box20987_10_gram36.checkToFrom row20987Orientation.signs (fun _ => false) box20987_10_gram35_left = true :=
  Tree.checkToFrom_close_eq box20987_10_gram36_run (by decide +kernel)

private def box20987_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_10_gram35_right.bind (run row20987Orientation.signs 32 0x875187b085b975b980b7b5838173807397538753b5327532703287b1b58198715371b370b2707140321085b993b893b797b591b5857381732173b5327532703287b19871b571537187b0b370b2707140b1302130b320321097b591b59175817321738073b5327532703287b1b5715371b370b2707140b1302130b320321081732173703287b1b370b2703270714071307320))).map Grid.toRows)
private def box20987_10_gram37_run0 : Option (Grid 12) := box20987_10_gram37_run0Rows.map Grid.ofRows
private theorem box20987_10_gram37_run0_eq : (box20987_10_gram35_right.bind (run row20987Orientation.signs 32 0x875187b085b975b980b7b5838173807397538753b5327532703287b1b58198715371b370b2707140321085b993b893b797b591b5857381732173b5327532703287b19871b571537187b0b370b2707140b1302130b320321097b591b59175817321738073b5327532703287b1b5715371b370b2707140b1302130b320321081732173703287b1b370b2703270714071307320)) = box20987_10_gram37_run0 := by decide +kernel

private def box20987_10_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_10_gram37_run0.bind (run row20987Orientation.signs 32 0x875187b085b975b980b7b5838173807397538753b5327532703287b1b58198715371b370b2707140321085b993b893b797b591b5857381732173b5327532703287b19871b571537187b0b370b2707140b130))).map Grid.toRows)
private def box20987_10_gram37_run32 : Option (Grid 12) := box20987_10_gram37_run32Rows.map Grid.ofRows
private theorem box20987_10_gram37_run32_eq : (box20987_10_gram37_run0.bind (run row20987Orientation.signs 32 0x875187b085b975b980b7b5838173807397538753b5327532703287b1b58198715371b370b2707140321085b993b893b797b591b5857381732173b5327532703287b19871b571537187b0b370b2707140b130)) = box20987_10_gram37_run32 := by decide +kernel

private def box20987_10_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_10_gram37_run32.bind (run row20987Orientation.signs 9 0x875187b085b975b980b7b583817380739753))).map Grid.toRows)
private def box20987_10_gram37_run64 : Option (Grid 12) := box20987_10_gram37_run64Rows.map Grid.ofRows
private theorem box20987_10_gram37_run64_eq : (box20987_10_gram37_run32.bind (run row20987Orientation.signs 9 0x875187b085b975b980b7b583817380739753)) = box20987_10_gram37_run64 := by decide +kernel

private theorem box20987_10_gram37_run : box20987_10_gram35_right.bind (run row20987Orientation.signs 73 0x875187b085b975b980b7b5838173807397538753b5327532703287b1b58198715371b370b2707140321085b993b893b797b591b5857381732173b5327532703287b19871b571537187b0b370b2707140b1302130b320321097b591b59175817321738073b5327532703287b1b5715371b370b2707140b1302130b320321081732173703287b1b370b2703270714071307320) = box20987_10_gram37_run64 :=
  run_from_eq row20987Orientation.signs 32 41 0x875187b085b975b980b7b5838173807397538753b5327532703287b1b58198715371b370b2707140321085b993b893b797b591b5857381732173b5327532703287b19871b571537187b0b370b2707140b1302130b320321097b591b59175817321738073b5327532703287b1b5715371b370b2707140b1302130b320321081732173703287b1b370b2703270714071307320 box20987_10_gram37_run0_eq (run_from_eq row20987Orientation.signs 32 9 0x875187b085b975b980b7b5838173807397538753b5327532703287b1b58198715371b370b2707140321085b993b893b797b591b5857381732173b5327532703287b19871b571537187b0b370b2707140b130 box20987_10_gram37_run32_eq (box20987_10_gram37_run64_eq))

def box20987_10_gram37 : Tree 12 := .close 73 0x875187b085b975b980b7b5838173807397538753b5327532703287b1b58198715371b370b2707140321085b993b893b797b591b5857381732173b5327532703287b19871b571537187b0b370b2707140b1302130b320321097b591b59175817321738073b5327532703287b1b5715371b370b2707140b1302130b320321081732173703287b1b370b2703270714071307320
private theorem box20987_10_gram37_checked : box20987_10_gram37.checkToFrom row20987Orientation.signs (fun _ => false) box20987_10_gram35_right = true :=
  Tree.checkToFrom_close_eq box20987_10_gram37_run (by decide +kernel)

def box20987_10_gram35 : Tree 12 := .split 17 0x7032423132b0b270b1302130b320703232b0b370b270b320703287b032b0b370b270 0 7 (116621501169919) box20987_10_gram36 box20987_10_gram37
private theorem box20987_10_gram35_checked : box20987_10_gram35.checkToFrom row20987Orientation.signs (fun _ => false) box20987_10_gram31_right = true :=
  Tree.checkToFrom_split_eq box20987_10_gram35_run box20987_10_gram35_left_eq box20987_10_gram35_right_eq box20987_10_gram36_checked box20987_10_gram37_checked

def box20987_10_gram31 : Tree 12 := .split 2 0x60727640 0 11 (120426604191105) box20987_10_gram32 box20987_10_gram35
private theorem box20987_10_gram31_checked : box20987_10_gram31.checkToFrom row20987Orientation.signs (fun _ => false) box20987_10_gram29_right = true :=
  Tree.checkToFrom_split_eq box20987_10_gram31_run box20987_10_gram31_left_eq box20987_10_gram31_right_eq box20987_10_gram32_checked box20987_10_gram35_checked

def box20987_10_gram29 : Tree 12 := .split 0 0x0 0 7 (104948593364328) box20987_10_gram30 box20987_10_gram31
private theorem box20987_10_gram29_checked : box20987_10_gram29.checkToFrom row20987Orientation.signs (fun _ => false) box20987_10_gram19_right = true :=
  Tree.checkToFrom_split_eq box20987_10_gram29_run box20987_10_gram29_left_eq box20987_10_gram29_right_eq box20987_10_gram30_checked box20987_10_gram31_checked

def box20987_10_gram19 : Tree 12 := .split 2 0x73647640 0 11 (102941589406372) box20987_10_gram20 box20987_10_gram29
private theorem box20987_10_gram19_checked : box20987_10_gram19.checkToFrom row20987Orientation.signs (fun _ => false) box20987_10_gram17_right = true :=
  Tree.checkToFrom_split_eq box20987_10_gram19_run box20987_10_gram19_left_eq box20987_10_gram19_right_eq box20987_10_gram20_checked box20987_10_gram29_checked

def box20987_10_gram17 : Tree 12 := .split 0 0x0 0 7 (79498455709666) box20987_10_gram18 box20987_10_gram19
theorem box20987_10_gram17_checked : box20987_10_gram17.checkToFrom row20987Orientation.signs (fun _ => false) box20987_10_gram16_left = true :=
  Tree.checkToFrom_split_eq box20987_10_gram17_run box20987_10_gram17_left_eq box20987_10_gram17_right_eq box20987_10_gram18_checked box20987_10_gram19_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
