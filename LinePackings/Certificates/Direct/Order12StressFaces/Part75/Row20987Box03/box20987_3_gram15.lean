module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box03.Bounds

/-! # Gram checks for row 20987 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box20987_3_gram15_run : box20987_3_gram14_left.bind (run row20987Orientation.signs 0 0x0) = box20987_3_gram14_left :=
  run_from_zero row20987Orientation.signs 0 box20987_3_gram14_left

private def box20987_3_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_3_gram14_left 0 0 0 7 (84242850680812) false).map Grid.toRows)
private def box20987_3_gram15_left : Option (Grid 12) := box20987_3_gram15_leftRows.map Grid.ofRows
private theorem box20987_3_gram15_left_eq : splitChild? row20987Orientation.signs box20987_3_gram14_left 0 0 0 7 (84242850680812) false = box20987_3_gram15_left := by decide +kernel

private def box20987_3_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_3_gram14_left 0 0 0 7 (84242850680812) true).map Grid.toRows)
private def box20987_3_gram15_right : Option (Grid 12) := box20987_3_gram15_rightRows.map Grid.ofRows
private theorem box20987_3_gram15_right_eq : splitChild? row20987Orientation.signs box20987_3_gram14_left 0 0 0 7 (84242850680812) true = box20987_3_gram15_right := by decide +kernel

private def box20987_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_3_gram15_left.bind (run row20987Orientation.signs 5 0x75317540734071407130))).map Grid.toRows)
private def box20987_3_gram16_run0 : Option (Grid 12) := box20987_3_gram16_run0Rows.map Grid.ofRows
private theorem box20987_3_gram16_run0_eq : (box20987_3_gram15_left.bind (run row20987Orientation.signs 5 0x75317540734071407130)) = box20987_3_gram16_run0 := by decide +kernel

private theorem box20987_3_gram16_run : box20987_3_gram15_left.bind (run row20987Orientation.signs 5 0x75317540734071407130) = box20987_3_gram16_run0 :=
  box20987_3_gram16_run0_eq

def box20987_3_gram16 : Tree 12 := .close 5 0x75317540734071407130
private theorem box20987_3_gram16_checked : box20987_3_gram16.checkToFrom row20987Orientation.signs (fun _ => false) box20987_3_gram15_left = true :=
  Tree.checkToFrom_close_eq box20987_3_gram16_run (by decide +kernel)

private def box20987_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_3_gram15_right.bind (run row20987Orientation.signs 1 0x7640))).map Grid.toRows)
private def box20987_3_gram17_run0 : Option (Grid 12) := box20987_3_gram17_run0Rows.map Grid.ofRows
private theorem box20987_3_gram17_run0_eq : (box20987_3_gram15_right.bind (run row20987Orientation.signs 1 0x7640)) = box20987_3_gram17_run0 := by decide +kernel

private theorem box20987_3_gram17_run : box20987_3_gram15_right.bind (run row20987Orientation.signs 1 0x7640) = box20987_3_gram17_run0 :=
  box20987_3_gram17_run0_eq

private def box20987_3_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_3_gram17_run0 0 0 0 11 (96660534687338) false).map Grid.toRows)
private def box20987_3_gram17_left : Option (Grid 12) := box20987_3_gram17_leftRows.map Grid.ofRows
private theorem box20987_3_gram17_left_eq : splitChild? row20987Orientation.signs box20987_3_gram17_run0 0 0 0 11 (96660534687338) false = box20987_3_gram17_left := by decide +kernel

private def box20987_3_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_3_gram17_run0 0 0 0 11 (96660534687338) true).map Grid.toRows)
private def box20987_3_gram17_right : Option (Grid 12) := box20987_3_gram17_rightRows.map Grid.ofRows
private theorem box20987_3_gram17_right_eq : splitChild? row20987Orientation.signs box20987_3_gram17_run0 0 0 0 11 (96660534687338) true = box20987_3_gram17_right := by decide +kernel

private def box20987_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_3_gram17_left.bind (run row20987Orientation.signs 2 0xb672b270))).map Grid.toRows)
private def box20987_3_gram18_run0 : Option (Grid 12) := box20987_3_gram18_run0Rows.map Grid.ofRows
private theorem box20987_3_gram18_run0_eq : (box20987_3_gram17_left.bind (run row20987Orientation.signs 2 0xb672b270)) = box20987_3_gram18_run0 := by decide +kernel

private theorem box20987_3_gram18_run : box20987_3_gram17_left.bind (run row20987Orientation.signs 2 0xb672b270) = box20987_3_gram18_run0 :=
  box20987_3_gram18_run0_eq

private def box20987_3_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_3_gram18_run0 0 0 0 7 (108835684311053) false).map Grid.toRows)
private def box20987_3_gram18_left : Option (Grid 12) := box20987_3_gram18_leftRows.map Grid.ofRows
private theorem box20987_3_gram18_left_eq : splitChild? row20987Orientation.signs box20987_3_gram18_run0 0 0 0 7 (108835684311053) false = box20987_3_gram18_left := by decide +kernel

private def box20987_3_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_3_gram18_run0 0 0 0 7 (108835684311053) true).map Grid.toRows)
private def box20987_3_gram18_right : Option (Grid 12) := box20987_3_gram18_rightRows.map Grid.ofRows
private theorem box20987_3_gram18_right_eq : splitChild? row20987Orientation.signs box20987_3_gram18_run0 0 0 0 7 (108835684311053) true = box20987_3_gram18_right := by decide +kernel

private def box20987_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_3_gram18_left.bind (run row20987Orientation.signs 32 0x98a69875967565748673857386436543637298719671537187b076406340714085b997b591b5b5747354705480b360525371b5406540b3406574507473547154b47054707540b430b13060725471537150717541b3707640734071407130))).map Grid.toRows)
private def box20987_3_gram19_run0 : Option (Grid 12) := box20987_3_gram19_run0Rows.map Grid.ofRows
private theorem box20987_3_gram19_run0_eq : (box20987_3_gram18_left.bind (run row20987Orientation.signs 32 0x98a69875967565748673857386436543637298719671537187b076406340714085b997b591b5b5747354705480b360525371b5406540b3406574507473547154b47054707540b430b13060725471537150717541b3707640734071407130)) = box20987_3_gram19_run0 := by decide +kernel

private def box20987_3_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_3_gram19_run0.bind (run row20987Orientation.signs 15 0x98a69875967565748673857386436543637298719671537187b076406340))).map Grid.toRows)
private def box20987_3_gram19_run32 : Option (Grid 12) := box20987_3_gram19_run32Rows.map Grid.ofRows
private theorem box20987_3_gram19_run32_eq : (box20987_3_gram19_run0.bind (run row20987Orientation.signs 15 0x98a69875967565748673857386436543637298719671537187b076406340)) = box20987_3_gram19_run32 := by decide +kernel

private theorem box20987_3_gram19_run : box20987_3_gram18_left.bind (run row20987Orientation.signs 47 0x98a69875967565748673857386436543637298719671537187b076406340714085b997b591b5b5747354705480b360525371b5406540b3406574507473547154b47054707540b430b13060725471537150717541b3707640734071407130) = box20987_3_gram19_run32 :=
  run_from_eq row20987Orientation.signs 32 15 0x98a69875967565748673857386436543637298719671537187b076406340714085b997b591b5b5747354705480b360525371b5406540b3406574507473547154b47054707540b430b13060725471537150717541b3707640734071407130 box20987_3_gram19_run0_eq (box20987_3_gram19_run32_eq)

def box20987_3_gram19 : Tree 12 := .close 47 0x98a69875967565748673857386436543637298719671537187b076406340714085b997b591b5b5747354705480b360525371b5406540b3406574507473547154b47054707540b430b13060725471537150717541b3707640734071407130
private theorem box20987_3_gram19_checked : box20987_3_gram19.checkToFrom row20987Orientation.signs (fun _ => false) box20987_3_gram18_left = true :=
  Tree.checkToFrom_close_eq box20987_3_gram19_run (by decide +kernel)

private def box20987_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_3_gram18_right.bind (run row20987Orientation.signs 18 0x7032b6703270b46063406140213073646072b670764063406072703232b0b370b2707640))).map Grid.toRows)
private def box20987_3_gram20_run0 : Option (Grid 12) := box20987_3_gram20_run0Rows.map Grid.ofRows
private theorem box20987_3_gram20_run0_eq : (box20987_3_gram18_right.bind (run row20987Orientation.signs 18 0x7032b6703270b46063406140213073646072b670764063406072703232b0b370b2707640)) = box20987_3_gram20_run0 := by decide +kernel

private theorem box20987_3_gram20_run : box20987_3_gram18_right.bind (run row20987Orientation.signs 18 0x7032b6703270b46063406140213073646072b670764063406072703232b0b370b2707640) = box20987_3_gram20_run0 :=
  box20987_3_gram20_run0_eq

private def box20987_3_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_3_gram20_run0 0 0 0 11 (78559686007520) false).map Grid.toRows)
private def box20987_3_gram20_left : Option (Grid 12) := box20987_3_gram20_leftRows.map Grid.ofRows
private theorem box20987_3_gram20_left_eq : splitChild? row20987Orientation.signs box20987_3_gram20_run0 0 0 0 11 (78559686007520) false = box20987_3_gram20_left := by decide +kernel

private def box20987_3_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_3_gram20_run0 0 0 0 11 (78559686007520) true).map Grid.toRows)
private def box20987_3_gram20_right : Option (Grid 12) := box20987_3_gram20_rightRows.map Grid.ofRows
private theorem box20987_3_gram20_right_eq : splitChild? row20987Orientation.signs box20987_3_gram20_run0 0 0 0 11 (78559686007520) true = box20987_3_gram20_right := by decide +kernel

private def box20987_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_3_gram20_left.bind (run row20987Orientation.signs 32 0x75b99753b5327532934193b894b1987132b091b59175736487b3b532753297b17140b13091b5b573b273b532b2707640b340b1307132703232b0b470b370b270))).map Grid.toRows)
private def box20987_3_gram21_run0 : Option (Grid 12) := box20987_3_gram21_run0Rows.map Grid.ofRows
private theorem box20987_3_gram21_run0_eq : (box20987_3_gram20_left.bind (run row20987Orientation.signs 32 0x75b99753b5327532934193b894b1987132b091b59175736487b3b532753297b17140b13091b5b573b273b532b2707640b340b1307132703232b0b470b370b270)) = box20987_3_gram21_run0 := by decide +kernel

private theorem box20987_3_gram21_run : box20987_3_gram20_left.bind (run row20987Orientation.signs 32 0x75b99753b5327532934193b894b1987132b091b59175736487b3b532753297b17140b13091b5b573b273b532b2707640b340b1307132703232b0b470b370b270) = box20987_3_gram21_run0 :=
  box20987_3_gram21_run0_eq

def box20987_3_gram21 : Tree 12 := .close 32 0x75b99753b5327532934193b894b1987132b091b59175736487b3b532753297b17140b13091b5b573b273b532b2707640b340b1307132703232b0b470b370b270
private theorem box20987_3_gram21_checked : box20987_3_gram21.checkToFrom row20987Orientation.signs (fun _ => false) box20987_3_gram20_left = true :=
  Tree.checkToFrom_close_eq box20987_3_gram21_run (by decide +kernel)

private def box20987_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_3_gram20_right.bind (run row20987Orientation.signs 11 0xb13080b3b340b47075327032806132b0b370b270b460))).map Grid.toRows)
private def box20987_3_gram22_run0 : Option (Grid 12) := box20987_3_gram22_run0Rows.map Grid.ofRows
private theorem box20987_3_gram22_run0_eq : (box20987_3_gram20_right.bind (run row20987Orientation.signs 11 0xb13080b3b340b47075327032806132b0b370b270b460)) = box20987_3_gram22_run0 := by decide +kernel

private theorem box20987_3_gram22_run : box20987_3_gram20_right.bind (run row20987Orientation.signs 11 0xb13080b3b340b47075327032806132b0b370b270b460) = box20987_3_gram22_run0 :=
  box20987_3_gram22_run0_eq

private def box20987_3_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_3_gram22_run0 0 0 0 7 (120197963564858) false).map Grid.toRows)
private def box20987_3_gram22_left : Option (Grid 12) := box20987_3_gram22_leftRows.map Grid.ofRows
private theorem box20987_3_gram22_left_eq : splitChild? row20987Orientation.signs box20987_3_gram22_run0 0 0 0 7 (120197963564858) false = box20987_3_gram22_left := by decide +kernel

private def box20987_3_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_3_gram22_run0 0 0 0 7 (120197963564858) true).map Grid.toRows)
private def box20987_3_gram22_right : Option (Grid 12) := box20987_3_gram22_rightRows.map Grid.ofRows
private theorem box20987_3_gram22_right_eq : splitChild? row20987Orientation.signs box20987_3_gram22_run0 0 0 0 7 (120197963564858) true = box20987_3_gram22_right := by decide +kernel

private def box20987_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_3_gram22_left.bind (run row20987Orientation.signs 32 0xa9859875a58497b3857384636372753254719371537187b084b03270b340634093b893b7918785a6a48697b591b56574736487b386b380b3b683b5736573846363726072b532753254715371806186b084b0b670b470b370b27032707640734071407130))).map Grid.toRows)
private def box20987_3_gram23_run0 : Option (Grid 12) := box20987_3_gram23_run0Rows.map Grid.ofRows
private theorem box20987_3_gram23_run0_eq : (box20987_3_gram22_left.bind (run row20987Orientation.signs 32 0xa9859875a58497b3857384636372753254719371537187b084b03270b340634093b893b7918785a6a48697b591b56574736487b386b380b3b683b5736573846363726072b532753254715371806186b084b0b670b470b370b27032707640734071407130)) = box20987_3_gram23_run0 := by decide +kernel

private def box20987_3_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_3_gram23_run0.bind (run row20987Orientation.signs 18 0xa9859875a58497b3857384636372753254719371537187b084b03270b340634093b893b7))).map Grid.toRows)
private def box20987_3_gram23_run32 : Option (Grid 12) := box20987_3_gram23_run32Rows.map Grid.ofRows
private theorem box20987_3_gram23_run32_eq : (box20987_3_gram23_run0.bind (run row20987Orientation.signs 18 0xa9859875a58497b3857384636372753254719371537187b084b03270b340634093b893b7)) = box20987_3_gram23_run32 := by decide +kernel

private theorem box20987_3_gram23_run : box20987_3_gram22_left.bind (run row20987Orientation.signs 50 0xa9859875a58497b3857384636372753254719371537187b084b03270b340634093b893b7918785a6a48697b591b56574736487b386b380b3b683b5736573846363726072b532753254715371806186b084b0b670b470b370b27032707640734071407130) = box20987_3_gram23_run32 :=
  run_from_eq row20987Orientation.signs 32 18 0xa9859875a58497b3857384636372753254719371537187b084b03270b340634093b893b7918785a6a48697b591b56574736487b386b380b3b683b5736573846363726072b532753254715371806186b084b0b670b470b370b27032707640734071407130 box20987_3_gram23_run0_eq (box20987_3_gram23_run32_eq)

def box20987_3_gram23 : Tree 12 := .close 50 0xa9859875a58497b3857384636372753254719371537187b084b03270b340634093b893b7918785a6a48697b591b56574736487b386b380b3b683b5736573846363726072b532753254715371806186b084b0b670b470b370b27032707640734071407130
private theorem box20987_3_gram23_checked : box20987_3_gram23.checkToFrom row20987Orientation.signs (fun _ => false) box20987_3_gram22_left = true :=
  Tree.checkToFrom_close_eq box20987_3_gram23_run (by decide +kernel)

private def box20987_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_3_gram22_right.bind (run row20987Orientation.signs 25 0x879598758573753297b19871537187b032b0b3407140b13097b591b5917580b3b5738073b532b470b370b270327071307320))).map Grid.toRows)
private def box20987_3_gram24_run0 : Option (Grid 12) := box20987_3_gram24_run0Rows.map Grid.ofRows
private theorem box20987_3_gram24_run0_eq : (box20987_3_gram22_right.bind (run row20987Orientation.signs 25 0x879598758573753297b19871537187b032b0b3407140b13097b591b5917580b3b5738073b532b470b370b270327071307320)) = box20987_3_gram24_run0 := by decide +kernel

private theorem box20987_3_gram24_run : box20987_3_gram22_right.bind (run row20987Orientation.signs 25 0x879598758573753297b19871537187b032b0b3407140b13097b591b5917580b3b5738073b532b470b370b270327071307320) = box20987_3_gram24_run0 :=
  box20987_3_gram24_run0_eq

def box20987_3_gram24 : Tree 12 := .close 25 0x879598758573753297b19871537187b032b0b3407140b13097b591b5917580b3b5738073b532b470b370b270327071307320
private theorem box20987_3_gram24_checked : box20987_3_gram24.checkToFrom row20987Orientation.signs (fun _ => false) box20987_3_gram22_right = true :=
  Tree.checkToFrom_close_eq box20987_3_gram24_run (by decide +kernel)

def box20987_3_gram22 : Tree 12 := .split 11 0xb13080b3b340b47075327032806132b0b370b270b460 0 7 (120197963564858) box20987_3_gram23 box20987_3_gram24
private theorem box20987_3_gram22_checked : box20987_3_gram22.checkToFrom row20987Orientation.signs (fun _ => false) box20987_3_gram20_right = true :=
  Tree.checkToFrom_split_eq box20987_3_gram22_run box20987_3_gram22_left_eq box20987_3_gram22_right_eq box20987_3_gram23_checked box20987_3_gram24_checked

def box20987_3_gram20 : Tree 12 := .split 18 0x7032b6703270b46063406140213073646072b670764063406072703232b0b370b2707640 0 11 (78559686007520) box20987_3_gram21 box20987_3_gram22
private theorem box20987_3_gram20_checked : box20987_3_gram20.checkToFrom row20987Orientation.signs (fun _ => false) box20987_3_gram18_right = true :=
  Tree.checkToFrom_split_eq box20987_3_gram20_run box20987_3_gram20_left_eq box20987_3_gram20_right_eq box20987_3_gram21_checked box20987_3_gram22_checked

def box20987_3_gram18 : Tree 12 := .split 2 0xb672b270 0 7 (108835684311053) box20987_3_gram19 box20987_3_gram20
private theorem box20987_3_gram18_checked : box20987_3_gram18.checkToFrom row20987Orientation.signs (fun _ => false) box20987_3_gram17_left = true :=
  Tree.checkToFrom_split_eq box20987_3_gram18_run box20987_3_gram18_left_eq box20987_3_gram18_right_eq box20987_3_gram19_checked box20987_3_gram20_checked

private def box20987_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_3_gram17_right.bind (run row20987Orientation.signs 2 0xb672b270))).map Grid.toRows)
private def box20987_3_gram25_run0 : Option (Grid 12) := box20987_3_gram25_run0Rows.map Grid.ofRows
private theorem box20987_3_gram25_run0_eq : (box20987_3_gram17_right.bind (run row20987Orientation.signs 2 0xb672b270)) = box20987_3_gram25_run0 := by decide +kernel

private theorem box20987_3_gram25_run : box20987_3_gram17_right.bind (run row20987Orientation.signs 2 0xb672b270) = box20987_3_gram25_run0 :=
  box20987_3_gram25_run0_eq

private def box20987_3_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_3_gram25_run0 0 0 0 7 (108835684311053) false).map Grid.toRows)
private def box20987_3_gram25_left : Option (Grid 12) := box20987_3_gram25_leftRows.map Grid.ofRows
private theorem box20987_3_gram25_left_eq : splitChild? row20987Orientation.signs box20987_3_gram25_run0 0 0 0 7 (108835684311053) false = box20987_3_gram25_left := by decide +kernel

private def box20987_3_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_3_gram25_run0 0 0 0 7 (108835684311053) true).map Grid.toRows)
private def box20987_3_gram25_right : Option (Grid 12) := box20987_3_gram25_rightRows.map Grid.ofRows
private theorem box20987_3_gram25_right_eq : splitChild? row20987Orientation.signs box20987_3_gram25_run0 0 0 0 7 (108835684311053) true = box20987_3_gram25_right := by decide +kernel

private def box20987_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_3_gram25_left.bind (run row20987Orientation.signs 32 0xb5848573845385a6b574657486736543637287b18671537187b0b47054707640b5406340b1407140b47573547154705460526570b47054707540b430b130657450746072547153717541b3707640734071407130))).map Grid.toRows)
private def box20987_3_gram26_run0 : Option (Grid 12) := box20987_3_gram26_run0Rows.map Grid.ofRows
private theorem box20987_3_gram26_run0_eq : (box20987_3_gram25_left.bind (run row20987Orientation.signs 32 0xb5848573845385a6b574657486736543637287b18671537187b0b47054707640b5406340b1407140b47573547154705460526570b47054707540b430b130657450746072547153717541b3707640734071407130)) = box20987_3_gram26_run0 := by decide +kernel

private def box20987_3_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_3_gram26_run0.bind (run row20987Orientation.signs 10 0xb5848573845385a6b574657486736543637287b1))).map Grid.toRows)
private def box20987_3_gram26_run32 : Option (Grid 12) := box20987_3_gram26_run32Rows.map Grid.ofRows
private theorem box20987_3_gram26_run32_eq : (box20987_3_gram26_run0.bind (run row20987Orientation.signs 10 0xb5848573845385a6b574657486736543637287b1)) = box20987_3_gram26_run32 := by decide +kernel

private theorem box20987_3_gram26_run : box20987_3_gram25_left.bind (run row20987Orientation.signs 42 0xb5848573845385a6b574657486736543637287b18671537187b0b47054707640b5406340b1407140b47573547154705460526570b47054707540b430b130657450746072547153717541b3707640734071407130) = box20987_3_gram26_run32 :=
  run_from_eq row20987Orientation.signs 32 10 0xb5848573845385a6b574657486736543637287b18671537187b0b47054707640b5406340b1407140b47573547154705460526570b47054707540b430b130657450746072547153717541b3707640734071407130 box20987_3_gram26_run0_eq (box20987_3_gram26_run32_eq)

def box20987_3_gram26 : Tree 12 := .close 42 0xb5848573845385a6b574657486736543637287b18671537187b0b47054707640b5406340b1407140b47573547154705460526570b47054707540b430b130657450746072547153717541b3707640734071407130
private theorem box20987_3_gram26_checked : box20987_3_gram26.checkToFrom row20987Orientation.signs (fun _ => false) box20987_3_gram25_left = true :=
  Tree.checkToFrom_close_eq box20987_3_gram26_run (by decide +kernel)

private def box20987_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_3_gram25_right.bind (run row20987Orientation.signs 27 0x7364b460764042102130217384638643a0627032b6703270764063407140614073646072703232707640734063406072703276407320))).map Grid.toRows)
private def box20987_3_gram27_run0 : Option (Grid 12) := box20987_3_gram27_run0Rows.map Grid.ofRows
private theorem box20987_3_gram27_run0_eq : (box20987_3_gram25_right.bind (run row20987Orientation.signs 27 0x7364b460764042102130217384638643a0627032b6703270764063407140614073646072703232707640734063406072703276407320)) = box20987_3_gram27_run0 := by decide +kernel

private theorem box20987_3_gram27_run : box20987_3_gram25_right.bind (run row20987Orientation.signs 27 0x7364b460764042102130217384638643a0627032b6703270764063407140614073646072703232707640734063406072703276407320) = box20987_3_gram27_run0 :=
  box20987_3_gram27_run0_eq

private def box20987_3_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_3_gram27_run0 0 0 0 11 (114761383367156) false).map Grid.toRows)
private def box20987_3_gram27_left : Option (Grid 12) := box20987_3_gram27_leftRows.map Grid.ofRows
private theorem box20987_3_gram27_left_eq : splitChild? row20987Orientation.signs box20987_3_gram27_run0 0 0 0 11 (114761383367156) false = box20987_3_gram27_left := by decide +kernel

private def box20987_3_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_3_gram27_run0 0 0 0 11 (114761383367156) true).map Grid.toRows)
private def box20987_3_gram27_right : Option (Grid 12) := box20987_3_gram27_rightRows.map Grid.ofRows
private theorem box20987_3_gram27_right_eq : splitChild? row20987Orientation.signs box20987_3_gram27_run0 0 0 0 11 (114761383367156) true = box20987_3_gram27_right := by decide +kernel

private def box20987_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_3_gram27_left.bind (run row20987Orientation.signs 26 0x80b3806186b0b3407532b68186b0b470b13080b3703232b0b370b270b640b340b273703232b0b470b370b273703232b0b370b270))).map Grid.toRows)
private def box20987_3_gram28_run0 : Option (Grid 12) := box20987_3_gram28_run0Rows.map Grid.ofRows
private theorem box20987_3_gram28_run0_eq : (box20987_3_gram27_left.bind (run row20987Orientation.signs 26 0x80b3806186b0b3407532b68186b0b470b13080b3703232b0b370b270b640b340b273703232b0b470b370b273703232b0b370b270)) = box20987_3_gram28_run0 := by decide +kernel

private theorem box20987_3_gram28_run : box20987_3_gram27_left.bind (run row20987Orientation.signs 26 0x80b3806186b0b3407532b68186b0b470b13080b3703232b0b370b270b640b340b273703232b0b470b370b273703232b0b370b270) = box20987_3_gram28_run0 :=
  box20987_3_gram28_run0_eq

private def box20987_3_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_3_gram28_run0 0 0 0 7 (120367529307875) false).map Grid.toRows)
private def box20987_3_gram28_left : Option (Grid 12) := box20987_3_gram28_leftRows.map Grid.ofRows
private theorem box20987_3_gram28_left_eq : splitChild? row20987Orientation.signs box20987_3_gram28_run0 0 0 0 7 (120367529307875) false = box20987_3_gram28_left := by decide +kernel

private def box20987_3_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_3_gram28_run0 0 0 0 7 (120367529307875) true).map Grid.toRows)
private def box20987_3_gram28_right : Option (Grid 12) := box20987_3_gram28_rightRows.map Grid.ofRows
private theorem box20987_3_gram28_right_eq : splitChild? row20987Orientation.signs box20987_3_gram28_run0 0 0 0 7 (120367529307875) true = box20987_3_gram28_right := by decide +kernel

private def box20987_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_3_gram28_left.bind (run row20987Orientation.signs 32 0xa48585a4a58485737532547187b084b0327085a6a4866574736480b36573846386436372753254715371806186b084b0b670b470b37032707640734071407130))).map Grid.toRows)
private def box20987_3_gram29_run0 : Option (Grid 12) := box20987_3_gram29_run0Rows.map Grid.ofRows
private theorem box20987_3_gram29_run0_eq : (box20987_3_gram28_left.bind (run row20987Orientation.signs 32 0xa48585a4a58485737532547187b084b0327085a6a4866574736480b36573846386436372753254715371806186b084b0b670b470b37032707640734071407130)) = box20987_3_gram29_run0 := by decide +kernel

private theorem box20987_3_gram29_run : box20987_3_gram28_left.bind (run row20987Orientation.signs 32 0xa48585a4a58485737532547187b084b0327085a6a4866574736480b36573846386436372753254715371806186b084b0b670b470b37032707640734071407130) = box20987_3_gram29_run0 :=
  box20987_3_gram29_run0_eq

def box20987_3_gram29 : Tree 12 := .close 32 0xa48585a4a58485737532547187b084b0327085a6a4866574736480b36573846386436372753254715371806186b084b0b670b470b37032707640734071407130
private theorem box20987_3_gram29_checked : box20987_3_gram29.checkToFrom row20987Orientation.signs (fun _ => false) box20987_3_gram28_left = true :=
  Tree.checkToFrom_close_eq box20987_3_gram29_run (by decide +kernel)

private def box20987_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_3_gram28_right.bind (run row20987Orientation.signs 30 0x879598758573753297b19871537187b07140b130b320321097b591b5917580b3b57321738073b53275327032537132b0b370b2707140b13071307320))).map Grid.toRows)
private def box20987_3_gram30_run0 : Option (Grid 12) := box20987_3_gram30_run0Rows.map Grid.ofRows
private theorem box20987_3_gram30_run0_eq : (box20987_3_gram28_right.bind (run row20987Orientation.signs 30 0x879598758573753297b19871537187b07140b130b320321097b591b5917580b3b57321738073b53275327032537132b0b370b2707140b13071307320)) = box20987_3_gram30_run0 := by decide +kernel

private theorem box20987_3_gram30_run : box20987_3_gram28_right.bind (run row20987Orientation.signs 30 0x879598758573753297b19871537187b07140b130b320321097b591b5917580b3b57321738073b53275327032537132b0b370b2707140b13071307320) = box20987_3_gram30_run0 :=
  box20987_3_gram30_run0_eq

def box20987_3_gram30 : Tree 12 := .close 30 0x879598758573753297b19871537187b07140b130b320321097b591b5917580b3b57321738073b53275327032537132b0b370b2707140b13071307320
private theorem box20987_3_gram30_checked : box20987_3_gram30.checkToFrom row20987Orientation.signs (fun _ => false) box20987_3_gram28_right = true :=
  Tree.checkToFrom_close_eq box20987_3_gram30_run (by decide +kernel)

def box20987_3_gram28 : Tree 12 := .split 26 0x80b3806186b0b3407532b68186b0b470b13080b3703232b0b370b270b640b340b273703232b0b470b370b273703232b0b370b270 0 7 (120367529307875) box20987_3_gram29 box20987_3_gram30
private theorem box20987_3_gram28_checked : box20987_3_gram28.checkToFrom row20987Orientation.signs (fun _ => false) box20987_3_gram27_left = true :=
  Tree.checkToFrom_split_eq box20987_3_gram28_run box20987_3_gram28_left_eq box20987_3_gram28_right_eq box20987_3_gram29_checked box20987_3_gram30_checked

private def box20987_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_3_gram27_right.bind (run row20987Orientation.signs 32 0x63a8a3757364a783a573a762753287b186b032b0b270b160a740b64076407140b130b387a386a375a284a0847364b273827381738073a7627532703287b1b681826186b084b032b0b470b2704270a460a260b160a740b6407640b3407140b130b387a0847364a083827381738073703287b1b681806186b084b032b0b470b270b1607640b3407140b130b387a486a386b27381738073703287b1b681806186b084b032b0b470b160b640b3407140b130b3877364b27381738073703287b1b681806186b032b0b470b270b160b6407640b34081738073703287b1b68132b0b470b1607140b3878173703287b1b68186b032b0b160b640b130b3877364b2738173807387b1b6817640b34071408173703287b186b187b032b0b470b370b270b460b6407140b1307130703232b0b670b470b370b270))).map Grid.toRows)
private def box20987_3_gram31_run0 : Option (Grid 12) := box20987_3_gram31_run0Rows.map Grid.ofRows
private theorem box20987_3_gram31_run0_eq : (box20987_3_gram27_right.bind (run row20987Orientation.signs 32 0x63a8a3757364a783a573a762753287b186b032b0b270b160a740b64076407140b130b387a386a375a284a0847364b273827381738073a7627532703287b1b681826186b084b032b0b470b2704270a460a260b160a740b6407640b3407140b130b387a0847364a083827381738073703287b1b681806186b084b032b0b470b270b1607640b3407140b130b387a486a386b27381738073703287b1b681806186b084b032b0b470b160b640b3407140b130b3877364b27381738073703287b1b681806186b032b0b470b270b160b6407640b34081738073703287b1b68132b0b470b1607140b3878173703287b1b68186b032b0b160b640b130b3877364b2738173807387b1b6817640b34071408173703287b186b187b032b0b470b370b270b460b6407140b1307130703232b0b670b470b370b270)) = box20987_3_gram31_run0 := by decide +kernel

private def box20987_3_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_3_gram31_run0.bind (run row20987Orientation.signs 32 0x63a8a3757364a783a573a762753287b186b032b0b270b160a740b64076407140b130b387a386a375a284a0847364b273827381738073a7627532703287b1b681826186b084b032b0b470b2704270a460a260b160a740b6407640b3407140b130b387a0847364a083827381738073703287b1b681806186b084b032b0b470b270b1607640b3407140b130b387a486a386b27381738073703287b1b681806186b084b032b0b470b160b640b3407140b130b3877364b27381738073703287b1b681806186b032b0b470b270b160b6407640b34081738073703287b1b68132b0b470b1607140b3878173703287b1b68186b032b0b160))).map Grid.toRows)
private def box20987_3_gram31_run32 : Option (Grid 12) := box20987_3_gram31_run32Rows.map Grid.ofRows
private theorem box20987_3_gram31_run32_eq : (box20987_3_gram31_run0.bind (run row20987Orientation.signs 32 0x63a8a3757364a783a573a762753287b186b032b0b270b160a740b64076407140b130b387a386a375a284a0847364b273827381738073a7627532703287b1b681826186b084b032b0b470b2704270a460a260b160a740b6407640b3407140b130b387a0847364a083827381738073703287b1b681806186b084b032b0b470b270b1607640b3407140b130b387a486a386b27381738073703287b1b681806186b084b032b0b470b160b640b3407140b130b3877364b27381738073703287b1b681806186b032b0b470b270b160b6407640b34081738073703287b1b68132b0b470b1607140b3878173703287b1b68186b032b0b160)) = box20987_3_gram31_run32 := by decide +kernel

private def box20987_3_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_3_gram31_run32.bind (run row20987Orientation.signs 32 0x63a8a3757364a783a573a762753287b186b032b0b270b160a740b64076407140b130b387a386a375a284a0847364b273827381738073a7627532703287b1b681826186b084b032b0b470b2704270a460a260b160a740b6407640b3407140b130b387a0847364a083827381738073703287b1b681806186b084b032b0b470b270b1607640b3407140b130b387a486a386b27381738073703287b1b681806186b084b032b0b470b160b640b3407140b130b3877364))).map Grid.toRows)
private def box20987_3_gram31_run64 : Option (Grid 12) := box20987_3_gram31_run64Rows.map Grid.ofRows
private theorem box20987_3_gram31_run64_eq : (box20987_3_gram31_run32.bind (run row20987Orientation.signs 32 0x63a8a3757364a783a573a762753287b186b032b0b270b160a740b64076407140b130b387a386a375a284a0847364b273827381738073a7627532703287b1b681826186b084b032b0b470b2704270a460a260b160a740b6407640b3407140b130b387a0847364a083827381738073703287b1b681806186b084b032b0b470b270b1607640b3407140b130b387a486a386b27381738073703287b1b681806186b084b032b0b470b160b640b3407140b130b3877364)) = box20987_3_gram31_run64 := by decide +kernel

private def box20987_3_gram31_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_3_gram31_run64.bind (run row20987Orientation.signs 32 0x63a8a3757364a783a573a762753287b186b032b0b270b160a740b64076407140b130b387a386a375a284a0847364b273827381738073a7627532703287b1b681826186b084b032b0b470b2704270a460a260b160a740b6407640b3407140b130b387a0847364a083827381738073703287b1b681))).map Grid.toRows)
private def box20987_3_gram31_run96 : Option (Grid 12) := box20987_3_gram31_run96Rows.map Grid.ofRows
private theorem box20987_3_gram31_run96_eq : (box20987_3_gram31_run64.bind (run row20987Orientation.signs 32 0x63a8a3757364a783a573a762753287b186b032b0b270b160a740b64076407140b130b387a386a375a284a0847364b273827381738073a7627532703287b1b681826186b084b032b0b470b2704270a460a260b160a740b6407640b3407140b130b387a0847364a083827381738073703287b1b681)) = box20987_3_gram31_run96 := by decide +kernel

private def box20987_3_gram31_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_3_gram31_run96.bind (run row20987Orientation.signs 26 0x63a8a3757364a783a573a762753287b186b032b0b270b160a740b64076407140b130b387a386a375a284a0847364b27382738173))).map Grid.toRows)
private def box20987_3_gram31_run128 : Option (Grid 12) := box20987_3_gram31_run128Rows.map Grid.ofRows
private theorem box20987_3_gram31_run128_eq : (box20987_3_gram31_run96.bind (run row20987Orientation.signs 26 0x63a8a3757364a783a573a762753287b186b032b0b270b160a740b64076407140b130b387a386a375a284a0847364b27382738173)) = box20987_3_gram31_run128 := by decide +kernel

private theorem box20987_3_gram31_run : box20987_3_gram27_right.bind (run row20987Orientation.signs 154 0x63a8a3757364a783a573a762753287b186b032b0b270b160a740b64076407140b130b387a386a375a284a0847364b273827381738073a7627532703287b1b681826186b084b032b0b470b2704270a460a260b160a740b6407640b3407140b130b387a0847364a083827381738073703287b1b681806186b084b032b0b470b270b1607640b3407140b130b387a486a386b27381738073703287b1b681806186b084b032b0b470b160b640b3407140b130b3877364b27381738073703287b1b681806186b032b0b470b270b160b6407640b34081738073703287b1b68132b0b470b1607140b3878173703287b1b68186b032b0b160b640b130b3877364b2738173807387b1b6817640b34071408173703287b186b187b032b0b470b370b270b460b6407140b1307130703232b0b670b470b370b270) = box20987_3_gram31_run128 :=
  run_from_eq row20987Orientation.signs 32 122 0x63a8a3757364a783a573a762753287b186b032b0b270b160a740b64076407140b130b387a386a375a284a0847364b273827381738073a7627532703287b1b681826186b084b032b0b470b2704270a460a260b160a740b6407640b3407140b130b387a0847364a083827381738073703287b1b681806186b084b032b0b470b270b1607640b3407140b130b387a486a386b27381738073703287b1b681806186b084b032b0b470b160b640b3407140b130b3877364b27381738073703287b1b681806186b032b0b470b270b160b6407640b34081738073703287b1b68132b0b470b1607140b3878173703287b1b68186b032b0b160b640b130b3877364b2738173807387b1b6817640b34071408173703287b186b187b032b0b470b370b270b460b6407140b1307130703232b0b670b470b370b270 box20987_3_gram31_run0_eq (run_from_eq row20987Orientation.signs 32 90 0x63a8a3757364a783a573a762753287b186b032b0b270b160a740b64076407140b130b387a386a375a284a0847364b273827381738073a7627532703287b1b681826186b084b032b0b470b2704270a460a260b160a740b6407640b3407140b130b387a0847364a083827381738073703287b1b681806186b084b032b0b470b270b1607640b3407140b130b387a486a386b27381738073703287b1b681806186b084b032b0b470b160b640b3407140b130b3877364b27381738073703287b1b681806186b032b0b470b270b160b6407640b34081738073703287b1b68132b0b470b1607140b3878173703287b1b68186b032b0b160 box20987_3_gram31_run32_eq (run_from_eq row20987Orientation.signs 32 58 0x63a8a3757364a783a573a762753287b186b032b0b270b160a740b64076407140b130b387a386a375a284a0847364b273827381738073a7627532703287b1b681826186b084b032b0b470b2704270a460a260b160a740b6407640b3407140b130b387a0847364a083827381738073703287b1b681806186b084b032b0b470b270b1607640b3407140b130b387a486a386b27381738073703287b1b681806186b084b032b0b470b160b640b3407140b130b3877364 box20987_3_gram31_run64_eq (run_from_eq row20987Orientation.signs 32 26 0x63a8a3757364a783a573a762753287b186b032b0b270b160a740b64076407140b130b387a386a375a284a0847364b273827381738073a7627532703287b1b681826186b084b032b0b470b2704270a460a260b160a740b6407640b3407140b130b387a0847364a083827381738073703287b1b681 box20987_3_gram31_run96_eq (box20987_3_gram31_run128_eq))))

def box20987_3_gram31 : Tree 12 := .close 154 0x63a8a3757364a783a573a762753287b186b032b0b270b160a740b64076407140b130b387a386a375a284a0847364b273827381738073a7627532703287b1b681826186b084b032b0b470b2704270a460a260b160a740b6407640b3407140b130b387a0847364a083827381738073703287b1b681806186b084b032b0b470b270b1607640b3407140b130b387a486a386b27381738073703287b1b681806186b084b032b0b470b160b640b3407140b130b3877364b27381738073703287b1b681806186b032b0b470b270b160b6407640b34081738073703287b1b68132b0b470b1607140b3878173703287b1b68186b032b0b160b640b130b3877364b2738173807387b1b6817640b34071408173703287b186b187b032b0b470b370b270b460b6407140b1307130703232b0b670b470b370b270
private theorem box20987_3_gram31_checked : box20987_3_gram31.checkToFrom row20987Orientation.signs (fun _ => false) box20987_3_gram27_right = true :=
  Tree.checkToFrom_close_eq box20987_3_gram31_run (by decide +kernel)

def box20987_3_gram27 : Tree 12 := .split 27 0x7364b460764042102130217384638643a0627032b6703270764063407140614073646072703232707640734063406072703276407320 0 11 (114761383367156) box20987_3_gram28 box20987_3_gram31
private theorem box20987_3_gram27_checked : box20987_3_gram27.checkToFrom row20987Orientation.signs (fun _ => false) box20987_3_gram25_right = true :=
  Tree.checkToFrom_split_eq box20987_3_gram27_run box20987_3_gram27_left_eq box20987_3_gram27_right_eq box20987_3_gram28_checked box20987_3_gram31_checked

def box20987_3_gram25 : Tree 12 := .split 2 0xb672b270 0 7 (108835684311053) box20987_3_gram26 box20987_3_gram27
private theorem box20987_3_gram25_checked : box20987_3_gram25.checkToFrom row20987Orientation.signs (fun _ => false) box20987_3_gram17_right = true :=
  Tree.checkToFrom_split_eq box20987_3_gram25_run box20987_3_gram25_left_eq box20987_3_gram25_right_eq box20987_3_gram26_checked box20987_3_gram27_checked

def box20987_3_gram17 : Tree 12 := .split 1 0x7640 0 11 (96660534687338) box20987_3_gram18 box20987_3_gram25
private theorem box20987_3_gram17_checked : box20987_3_gram17.checkToFrom row20987Orientation.signs (fun _ => false) box20987_3_gram15_right = true :=
  Tree.checkToFrom_split_eq box20987_3_gram17_run box20987_3_gram17_left_eq box20987_3_gram17_right_eq box20987_3_gram18_checked box20987_3_gram25_checked

def box20987_3_gram15 : Tree 12 := .split 0 0x0 0 7 (84242850680812) box20987_3_gram16 box20987_3_gram17
theorem box20987_3_gram15_checked : box20987_3_gram15.checkToFrom row20987Orientation.signs (fun _ => false) box20987_3_gram14_left = true :=
  Tree.checkToFrom_split_eq box20987_3_gram15_run box20987_3_gram15_left_eq box20987_3_gram15_right_eq box20987_3_gram16_checked box20987_3_gram17_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
