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
private theorem box20987_2_gram15_run : box20987_2_gram14_left.bind (run row20987Orientation.signs 0 0x0) = box20987_2_gram14_left :=
  run_from_zero row20987Orientation.signs 0 box20987_2_gram14_left

private def box20987_2_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_2_gram14_left 0 0 0 7 (85750018989752) false).map Grid.toRows)
private def box20987_2_gram15_left : Option (Grid 12) := box20987_2_gram15_leftRows.map Grid.ofRows
private theorem box20987_2_gram15_left_eq : splitChild? row20987Orientation.signs box20987_2_gram14_left 0 0 0 7 (85750018989752) false = box20987_2_gram15_left := by decide +kernel

private def box20987_2_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_2_gram14_left 0 0 0 7 (85750018989752) true).map Grid.toRows)
private def box20987_2_gram15_right : Option (Grid 12) := box20987_2_gram15_rightRows.map Grid.ofRows
private theorem box20987_2_gram15_right_eq : splitChild? row20987Orientation.signs box20987_2_gram14_left 0 0 0 7 (85750018989752) true = box20987_2_gram15_right := by decide +kernel

private def box20987_2_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_2_gram15_left.bind (run row20987Orientation.signs 5 0x75317540734071407130))).map Grid.toRows)
private def box20987_2_gram16_run0 : Option (Grid 12) := box20987_2_gram16_run0Rows.map Grid.ofRows
private theorem box20987_2_gram16_run0_eq : (box20987_2_gram15_left.bind (run row20987Orientation.signs 5 0x75317540734071407130)) = box20987_2_gram16_run0 := by decide +kernel

private theorem box20987_2_gram16_run : box20987_2_gram15_left.bind (run row20987Orientation.signs 5 0x75317540734071407130) = box20987_2_gram16_run0 :=
  box20987_2_gram16_run0_eq

def box20987_2_gram16 : Tree 12 := .close 5 0x75317540734071407130
private theorem box20987_2_gram16_checked : box20987_2_gram16.checkToFrom row20987Orientation.signs (fun _ => false) box20987_2_gram15_left = true :=
  Tree.checkToFrom_close_eq box20987_2_gram16_run (by decide +kernel)

private def box20987_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_2_gram15_right.bind (run row20987Orientation.signs 1 0x7640))).map Grid.toRows)
private def box20987_2_gram17_run0 : Option (Grid 12) := box20987_2_gram17_run0Rows.map Grid.ofRows
private theorem box20987_2_gram17_run0_eq : (box20987_2_gram15_right.bind (run row20987Orientation.signs 1 0x7640)) = box20987_2_gram17_run0 := by decide +kernel

private theorem box20987_2_gram17_run : box20987_2_gram15_right.bind (run row20987Orientation.signs 1 0x7640) = box20987_2_gram17_run0 :=
  box20987_2_gram17_run0_eq

private def box20987_2_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_2_gram17_run0 0 0 0 11 (96379755797343) false).map Grid.toRows)
private def box20987_2_gram17_left : Option (Grid 12) := box20987_2_gram17_leftRows.map Grid.ofRows
private theorem box20987_2_gram17_left_eq : splitChild? row20987Orientation.signs box20987_2_gram17_run0 0 0 0 11 (96379755797343) false = box20987_2_gram17_left := by decide +kernel

private def box20987_2_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_2_gram17_run0 0 0 0 11 (96379755797343) true).map Grid.toRows)
private def box20987_2_gram17_right : Option (Grid 12) := box20987_2_gram17_rightRows.map Grid.ofRows
private theorem box20987_2_gram17_right_eq : splitChild? row20987Orientation.signs box20987_2_gram17_run0 0 0 0 11 (96379755797343) true = box20987_2_gram17_right := by decide +kernel

private def box20987_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_2_gram17_left.bind (run row20987Orientation.signs 2 0xb672b270))).map Grid.toRows)
private def box20987_2_gram18_run0 : Option (Grid 12) := box20987_2_gram18_run0Rows.map Grid.ofRows
private theorem box20987_2_gram18_run0_eq : (box20987_2_gram17_left.bind (run row20987Orientation.signs 2 0xb672b270)) = box20987_2_gram18_run0 := by decide +kernel

private theorem box20987_2_gram18_run : box20987_2_gram17_left.bind (run row20987Orientation.signs 2 0xb672b270) = box20987_2_gram18_run0 :=
  box20987_2_gram18_run0_eq

private def box20987_2_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_2_gram18_run0 0 0 0 7 (109817398433161) false).map Grid.toRows)
private def box20987_2_gram18_left : Option (Grid 12) := box20987_2_gram18_leftRows.map Grid.ofRows
private theorem box20987_2_gram18_left_eq : splitChild? row20987Orientation.signs box20987_2_gram18_run0 0 0 0 7 (109817398433161) false = box20987_2_gram18_left := by decide +kernel

private def box20987_2_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_2_gram18_run0 0 0 0 7 (109817398433161) true).map Grid.toRows)
private def box20987_2_gram18_right : Option (Grid 12) := box20987_2_gram18_rightRows.map Grid.ofRows
private theorem box20987_2_gram18_right_eq : splitChild? row20987Orientation.signs box20987_2_gram18_run0 0 0 0 7 (109817398433161) true = box20987_2_gram18_right := by decide +kernel

private def box20987_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_2_gram18_left.bind (run row20987Orientation.signs 32 0x817687959875715486738573864381436372987187b084b0b47076406340614097b591b5b5747354705480b3846363726072605286715371806187b0b4705470b3707640b5406540b3406340b140714061406574507473547154705460526570b4705470b4607540b13054106574507460727532547153717541b67032707640734071407130))).map Grid.toRows)
private def box20987_2_gram19_run0 : Option (Grid 12) := box20987_2_gram19_run0Rows.map Grid.ofRows
private theorem box20987_2_gram19_run0_eq : (box20987_2_gram18_left.bind (run row20987Orientation.signs 32 0x817687959875715486738573864381436372987187b084b0b47076406340614097b591b5b5747354705480b3846363726072605286715371806187b0b4705470b3707640b5406540b3406340b140714061406574507473547154705460526570b4705470b4607540b13054106574507460727532547153717541b67032707640734071407130)) = box20987_2_gram19_run0 := by decide +kernel

private def box20987_2_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_2_gram19_run0.bind (run row20987Orientation.signs 32 0x817687959875715486738573864381436372987187b084b0b47076406340614097b591b5b5747354705480b3846363726072605286715371806187b0b4705470b3707640b540))).map Grid.toRows)
private def box20987_2_gram19_run32 : Option (Grid 12) := box20987_2_gram19_run32Rows.map Grid.ofRows
private theorem box20987_2_gram19_run32_eq : (box20987_2_gram19_run0.bind (run row20987Orientation.signs 32 0x817687959875715486738573864381436372987187b084b0b47076406340614097b591b5b5747354705480b3846363726072605286715371806187b0b4705470b3707640b540)) = box20987_2_gram19_run32 := by decide +kernel

private def box20987_2_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_2_gram19_run32.bind (run row20987Orientation.signs 3 0x817687959875))).map Grid.toRows)
private def box20987_2_gram19_run64 : Option (Grid 12) := box20987_2_gram19_run64Rows.map Grid.ofRows
private theorem box20987_2_gram19_run64_eq : (box20987_2_gram19_run32.bind (run row20987Orientation.signs 3 0x817687959875)) = box20987_2_gram19_run64 := by decide +kernel

private theorem box20987_2_gram19_run : box20987_2_gram18_left.bind (run row20987Orientation.signs 67 0x817687959875715486738573864381436372987187b084b0b47076406340614097b591b5b5747354705480b3846363726072605286715371806187b0b4705470b3707640b5406540b3406340b140714061406574507473547154705460526570b4705470b4607540b13054106574507460727532547153717541b67032707640734071407130) = box20987_2_gram19_run64 :=
  run_from_eq row20987Orientation.signs 32 35 0x817687959875715486738573864381436372987187b084b0b47076406340614097b591b5b5747354705480b3846363726072605286715371806187b0b4705470b3707640b5406540b3406340b140714061406574507473547154705460526570b4705470b4607540b13054106574507460727532547153717541b67032707640734071407130 box20987_2_gram19_run0_eq (run_from_eq row20987Orientation.signs 32 3 0x817687959875715486738573864381436372987187b084b0b47076406340614097b591b5b5747354705480b3846363726072605286715371806187b0b4705470b3707640b540 box20987_2_gram19_run32_eq (box20987_2_gram19_run64_eq))

def box20987_2_gram19 : Tree 12 := .close 67 0x817687959875715486738573864381436372987187b084b0b47076406340614097b591b5b5747354705480b3846363726072605286715371806187b0b4705470b3707640b5406540b3406340b140714061406574507473547154705460526570b4705470b4607540b13054106574507460727532547153717541b67032707640734071407130
private theorem box20987_2_gram19_checked : box20987_2_gram19.checkToFrom row20987Orientation.signs (fun _ => false) box20987_2_gram18_left = true :=
  Tree.checkToFrom_close_eq box20987_2_gram19_run (by decide +kernel)

private def box20987_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_2_gram18_right.bind (run row20987Orientation.signs 25 0xb47070323270736470323270b460b67076406340713073646072703232b0b370b270764063406072703232b0b370b2707640))).map Grid.toRows)
private def box20987_2_gram20_run0 : Option (Grid 12) := box20987_2_gram20_run0Rows.map Grid.ofRows
private theorem box20987_2_gram20_run0_eq : (box20987_2_gram18_right.bind (run row20987Orientation.signs 25 0xb47070323270736470323270b460b67076406340713073646072703232b0b370b270764063406072703232b0b370b2707640)) = box20987_2_gram20_run0 := by decide +kernel

private theorem box20987_2_gram20_run : box20987_2_gram18_right.bind (run row20987Orientation.signs 25 0xb47070323270736470323270b460b67076406340713073646072703232b0b370b270764063406072703232b0b370b2707640) = box20987_2_gram20_run0 :=
  box20987_2_gram20_run0_eq

private def box20987_2_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_2_gram20_run0 0 0 0 11 (78293683287015) false).map Grid.toRows)
private def box20987_2_gram20_left : Option (Grid 12) := box20987_2_gram20_leftRows.map Grid.ofRows
private theorem box20987_2_gram20_left_eq : splitChild? row20987Orientation.signs box20987_2_gram20_run0 0 0 0 11 (78293683287015) false = box20987_2_gram20_left := by decide +kernel

private def box20987_2_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_2_gram20_run0 0 0 0 11 (78293683287015) true).map Grid.toRows)
private def box20987_2_gram20_right : Option (Grid 12) := box20987_2_gram20_rightRows.map Grid.ofRows
private theorem box20987_2_gram20_right_eq : splitChild? row20987Orientation.signs box20987_2_gram20_run0 0 0 0 11 (78293683287015) true = box20987_2_gram20_right := by decide +kernel

private def box20987_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_2_gram20_left.bind (run row20987Orientation.signs 32 0x51b991b791b5b5739753b5327532934132b0b270b340b13093b891b59175736494b19871b470b370764097b17140b13091b5917587b3b573b273b5327532703232b0b370b270b340b130))).map Grid.toRows)
private def box20987_2_gram21_run0 : Option (Grid 12) := box20987_2_gram21_run0Rows.map Grid.ofRows
private theorem box20987_2_gram21_run0_eq : (box20987_2_gram20_left.bind (run row20987Orientation.signs 32 0x51b991b791b5b5739753b5327532934132b0b270b340b13093b891b59175736494b19871b470b370764097b17140b13091b5917587b3b573b273b5327532703232b0b370b270b340b130)) = box20987_2_gram21_run0 := by decide +kernel

private def box20987_2_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_2_gram21_run0.bind (run row20987Orientation.signs 5 0x51b991b791b5b5739753))).map Grid.toRows)
private def box20987_2_gram21_run32 : Option (Grid 12) := box20987_2_gram21_run32Rows.map Grid.ofRows
private theorem box20987_2_gram21_run32_eq : (box20987_2_gram21_run0.bind (run row20987Orientation.signs 5 0x51b991b791b5b5739753)) = box20987_2_gram21_run32 := by decide +kernel

private theorem box20987_2_gram21_run : box20987_2_gram20_left.bind (run row20987Orientation.signs 37 0x51b991b791b5b5739753b5327532934132b0b270b340b13093b891b59175736494b19871b470b370764097b17140b13091b5917587b3b573b273b5327532703232b0b370b270b340b130) = box20987_2_gram21_run32 :=
  run_from_eq row20987Orientation.signs 32 5 0x51b991b791b5b5739753b5327532934132b0b270b340b13093b891b59175736494b19871b470b370764097b17140b13091b5917587b3b573b273b5327532703232b0b370b270b340b130 box20987_2_gram21_run0_eq (box20987_2_gram21_run32_eq)

def box20987_2_gram21 : Tree 12 := .close 37 0x51b991b791b5b5739753b5327532934132b0b270b340b13093b891b59175736494b19871b470b370764097b17140b13091b5917587b3b573b273b5327532703232b0b370b270b340b130
private theorem box20987_2_gram21_checked : box20987_2_gram21.checkToFrom row20987Orientation.signs (fun _ => false) box20987_2_gram20_left = true :=
  Tree.checkToFrom_close_eq box20987_2_gram21_run (by decide +kernel)

private def box20987_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_2_gram20_right.bind (run row20987Orientation.signs 31 0x75b9975393b893b7987187b091b5917580b3b57397b18061b3407140b13091b59175b573b532753232b0b470b370b270b340b130b273703232b0b470b370))).map Grid.toRows)
private def box20987_2_gram22_run0 : Option (Grid 12) := box20987_2_gram22_run0Rows.map Grid.ofRows
private theorem box20987_2_gram22_run0_eq : (box20987_2_gram20_right.bind (run row20987Orientation.signs 31 0x75b9975393b893b7987187b091b5917580b3b57397b18061b3407140b13091b59175b573b532753232b0b470b370b270b340b130b273703232b0b470b370)) = box20987_2_gram22_run0 := by decide +kernel

private theorem box20987_2_gram22_run : box20987_2_gram20_right.bind (run row20987Orientation.signs 31 0x75b9975393b893b7987187b091b5917580b3b57397b18061b3407140b13091b59175b573b532753232b0b470b370b270b340b130b273703232b0b470b370) = box20987_2_gram22_run0 :=
  box20987_2_gram22_run0_eq

def box20987_2_gram22 : Tree 12 := .close 31 0x75b9975393b893b7987187b091b5917580b3b57397b18061b3407140b13091b59175b573b532753232b0b470b370b270b340b130b273703232b0b470b370
private theorem box20987_2_gram22_checked : box20987_2_gram22.checkToFrom row20987Orientation.signs (fun _ => false) box20987_2_gram20_right = true :=
  Tree.checkToFrom_close_eq box20987_2_gram22_run (by decide +kernel)

def box20987_2_gram20 : Tree 12 := .split 25 0xb47070323270736470323270b460b67076406340713073646072703232b0b370b270764063406072703232b0b370b2707640 0 11 (78293683287015) box20987_2_gram21 box20987_2_gram22
private theorem box20987_2_gram20_checked : box20987_2_gram20.checkToFrom row20987Orientation.signs (fun _ => false) box20987_2_gram18_right = true :=
  Tree.checkToFrom_split_eq box20987_2_gram20_run box20987_2_gram20_left_eq box20987_2_gram20_right_eq box20987_2_gram21_checked box20987_2_gram22_checked

def box20987_2_gram18 : Tree 12 := .split 2 0xb672b270 0 7 (109817398433161) box20987_2_gram19 box20987_2_gram20
private theorem box20987_2_gram18_checked : box20987_2_gram18.checkToFrom row20987Orientation.signs (fun _ => false) box20987_2_gram17_left = true :=
  Tree.checkToFrom_split_eq box20987_2_gram18_run box20987_2_gram18_left_eq box20987_2_gram18_right_eq box20987_2_gram19_checked box20987_2_gram20_checked

private def box20987_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_2_gram17_right.bind (run row20987Orientation.signs 2 0xb672b270))).map Grid.toRows)
private def box20987_2_gram23_run0 : Option (Grid 12) := box20987_2_gram23_run0Rows.map Grid.ofRows
private theorem box20987_2_gram23_run0_eq : (box20987_2_gram17_right.bind (run row20987Orientation.signs 2 0xb672b270)) = box20987_2_gram23_run0 := by decide +kernel

private theorem box20987_2_gram23_run : box20987_2_gram17_right.bind (run row20987Orientation.signs 2 0xb672b270) = box20987_2_gram23_run0 :=
  box20987_2_gram23_run0_eq

private def box20987_2_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_2_gram23_run0 0 0 0 7 (109817398433161) false).map Grid.toRows)
private def box20987_2_gram23_left : Option (Grid 12) := box20987_2_gram23_leftRows.map Grid.ofRows
private theorem box20987_2_gram23_left_eq : splitChild? row20987Orientation.signs box20987_2_gram23_run0 0 0 0 7 (109817398433161) false = box20987_2_gram23_left := by decide +kernel

private def box20987_2_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_2_gram23_run0 0 0 0 7 (109817398433161) true).map Grid.toRows)
private def box20987_2_gram23_right : Option (Grid 12) := box20987_2_gram23_rightRows.map Grid.ofRows
private theorem box20987_2_gram23_right_eq : splitChild? row20987Orientation.signs box20987_2_gram23_run0 0 0 0 7 (109817398433161) true = box20987_2_gram23_right := by decide +kernel

private def box20987_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_2_gram23_left.bind (run row20987Orientation.signs 32 0xb5848573845385a6b5746574867384636543637287b186715371b4707640b5406340b1407354715470546052b47054707540b430b1306574507454715371754187b06570b3707640734071407130))).map Grid.toRows)
private def box20987_2_gram24_run0 : Option (Grid 12) := box20987_2_gram24_run0Rows.map Grid.ofRows
private theorem box20987_2_gram24_run0_eq : (box20987_2_gram23_left.bind (run row20987Orientation.signs 32 0xb5848573845385a6b5746574867384636543637287b186715371b4707640b5406340b1407354715470546052b47054707540b430b1306574507454715371754187b06570b3707640734071407130)) = box20987_2_gram24_run0 := by decide +kernel

private def box20987_2_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_2_gram24_run0.bind (run row20987Orientation.signs 7 0xb5848573845385a6b57465748673))).map Grid.toRows)
private def box20987_2_gram24_run32 : Option (Grid 12) := box20987_2_gram24_run32Rows.map Grid.ofRows
private theorem box20987_2_gram24_run32_eq : (box20987_2_gram24_run0.bind (run row20987Orientation.signs 7 0xb5848573845385a6b57465748673)) = box20987_2_gram24_run32 := by decide +kernel

private theorem box20987_2_gram24_run : box20987_2_gram23_left.bind (run row20987Orientation.signs 39 0xb5848573845385a6b5746574867384636543637287b186715371b4707640b5406340b1407354715470546052b47054707540b430b1306574507454715371754187b06570b3707640734071407130) = box20987_2_gram24_run32 :=
  run_from_eq row20987Orientation.signs 32 7 0xb5848573845385a6b5746574867384636543637287b186715371b4707640b5406340b1407354715470546052b47054707540b430b1306574507454715371754187b06570b3707640734071407130 box20987_2_gram24_run0_eq (box20987_2_gram24_run32_eq)

def box20987_2_gram24 : Tree 12 := .close 39 0xb5848573845385a6b5746574867384636543637287b186715371b4707640b5406340b1407354715470546052b47054707540b430b1306574507454715371754187b06570b3707640734071407130
private theorem box20987_2_gram24_checked : box20987_2_gram24.checkToFrom row20987Orientation.signs (fun _ => false) box20987_2_gram23_left = true :=
  Tree.checkToFrom_close_eq box20987_2_gram24_run (by decide +kernel)

private def box20987_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_2_gram23_right.bind (run row20987Orientation.signs 32 0x714073647032b670b3703270b46076407032b6703270713042107364217384638643a06276406340714061402130736460727640607270323270764073407320))).map Grid.toRows)
private def box20987_2_gram25_run0 : Option (Grid 12) := box20987_2_gram25_run0Rows.map Grid.ofRows
private theorem box20987_2_gram25_run0_eq : (box20987_2_gram23_right.bind (run row20987Orientation.signs 32 0x714073647032b670b3703270b46076407032b6703270713042107364217384638643a06276406340714061402130736460727640607270323270764073407320)) = box20987_2_gram25_run0 := by decide +kernel

private theorem box20987_2_gram25_run : box20987_2_gram23_right.bind (run row20987Orientation.signs 32 0x714073647032b670b3703270b46076407032b6703270713042107364217384638643a06276406340714061402130736460727640607270323270764073407320) = box20987_2_gram25_run0 :=
  box20987_2_gram25_run0_eq

private def box20987_2_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_2_gram25_run0 0 0 0 11 (114465828307671) false).map Grid.toRows)
private def box20987_2_gram25_left : Option (Grid 12) := box20987_2_gram25_leftRows.map Grid.ofRows
private theorem box20987_2_gram25_left_eq : splitChild? row20987Orientation.signs box20987_2_gram25_run0 0 0 0 11 (114465828307671) false = box20987_2_gram25_left := by decide +kernel

private def box20987_2_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_2_gram25_run0 0 0 0 11 (114465828307671) true).map Grid.toRows)
private def box20987_2_gram25_right : Option (Grid 12) := box20987_2_gram25_rightRows.map Grid.ofRows
private theorem box20987_2_gram25_right_eq : splitChild? row20987Orientation.signs box20987_2_gram25_run0 0 0 0 11 (114465828307671) true = box20987_2_gram25_right := by decide +kernel

private def box20987_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_2_gram25_left.bind (run row20987Orientation.signs 32 0xa7b8a486a386a76487b086b084b0b640a48680737532b681806187b086b0b4707364817380737032b681806187b086b032b0b370b270b640764071407364817380737032b681806187b086b032b0b470b270b64076407140b130736480b3b273703280617640b34032b0b470b370b273703286b186b032b0b670b370b270b130))).map Grid.toRows)
private def box20987_2_gram26_run0 : Option (Grid 12) := box20987_2_gram26_run0Rows.map Grid.ofRows
private theorem box20987_2_gram26_run0_eq : (box20987_2_gram25_left.bind (run row20987Orientation.signs 32 0xa7b8a486a386a76487b086b084b0b640a48680737532b681806187b086b0b4707364817380737032b681806187b086b032b0b370b270b640764071407364817380737032b681806187b086b032b0b470b270b64076407140b130736480b3b273703280617640b34032b0b470b370b273703286b186b032b0b670b370b270b130)) = box20987_2_gram26_run0 := by decide +kernel

private def box20987_2_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_2_gram26_run0.bind (run row20987Orientation.signs 32 0xa7b8a486a386a76487b086b084b0b640a48680737532b681806187b086b0b4707364817380737032b681806187b086b032b0b370b270b6407640714073648173))).map Grid.toRows)
private def box20987_2_gram26_run32 : Option (Grid 12) := box20987_2_gram26_run32Rows.map Grid.ofRows
private theorem box20987_2_gram26_run32_eq : (box20987_2_gram26_run0.bind (run row20987Orientation.signs 32 0xa7b8a486a386a76487b086b084b0b640a48680737532b681806187b086b0b4707364817380737032b681806187b086b032b0b370b270b6407640714073648173)) = box20987_2_gram26_run32 := by decide +kernel

private theorem box20987_2_gram26_run : box20987_2_gram25_left.bind (run row20987Orientation.signs 64 0xa7b8a486a386a76487b086b084b0b640a48680737532b681806187b086b0b4707364817380737032b681806187b086b032b0b370b270b640764071407364817380737032b681806187b086b032b0b470b270b64076407140b130736480b3b273703280617640b34032b0b470b370b273703286b186b032b0b670b370b270b130) = box20987_2_gram26_run32 :=
  run_from_eq row20987Orientation.signs 32 32 0xa7b8a486a386a76487b086b084b0b640a48680737532b681806187b086b0b4707364817380737032b681806187b086b032b0b370b270b640764071407364817380737032b681806187b086b032b0b470b270b64076407140b130736480b3b273703280617640b34032b0b470b370b273703286b186b032b0b670b370b270b130 box20987_2_gram26_run0_eq (box20987_2_gram26_run32_eq)

private def box20987_2_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_2_gram26_run32 0 0 0 7 (121141309541236) false).map Grid.toRows)
private def box20987_2_gram26_left : Option (Grid 12) := box20987_2_gram26_leftRows.map Grid.ofRows
private theorem box20987_2_gram26_left_eq : splitChild? row20987Orientation.signs box20987_2_gram26_run32 0 0 0 7 (121141309541236) false = box20987_2_gram26_left := by decide +kernel

private def box20987_2_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_2_gram26_run32 0 0 0 7 (121141309541236) true).map Grid.toRows)
private def box20987_2_gram26_right : Option (Grid 12) := box20987_2_gram26_rightRows.map Grid.ofRows
private theorem box20987_2_gram26_right_eq : splitChild? row20987Orientation.signs box20987_2_gram26_run32 0 0 0 7 (121141309541236) true = box20987_2_gram26_right := by decide +kernel

private def box20987_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_2_gram26_left.bind (run row20987Orientation.signs 23 0x54a8a58785a6a486a7656574a764a5738573657384638643637275325471537187b084b0b4703270764073407140))).map Grid.toRows)
private def box20987_2_gram27_run0 : Option (Grid 12) := box20987_2_gram27_run0Rows.map Grid.ofRows
private theorem box20987_2_gram27_run0_eq : (box20987_2_gram26_left.bind (run row20987Orientation.signs 23 0x54a8a58785a6a486a7656574a764a5738573657384638643637275325471537187b084b0b4703270764073407140)) = box20987_2_gram27_run0 := by decide +kernel

private theorem box20987_2_gram27_run : box20987_2_gram26_left.bind (run row20987Orientation.signs 23 0x54a8a58785a6a486a7656574a764a5738573657384638643637275325471537187b084b0b4703270764073407140) = box20987_2_gram27_run0 :=
  box20987_2_gram27_run0_eq

def box20987_2_gram27 : Tree 12 := .close 23 0x54a8a58785a6a486a7656574a764a5738573657384638643637275325471537187b084b0b4703270764073407140
private theorem box20987_2_gram27_checked : box20987_2_gram27.checkToFrom row20987Orientation.signs (fun _ => false) box20987_2_gram26_left = true :=
  Tree.checkToFrom_close_eq box20987_2_gram27_run (by decide +kernel)

private def box20987_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_2_gram26_right.bind (run row20987Orientation.signs 22 0x879598758573753297b19871537187b0b13097b591b58073b53275327032537187b032b0b370b27071407320))).map Grid.toRows)
private def box20987_2_gram28_run0 : Option (Grid 12) := box20987_2_gram28_run0Rows.map Grid.ofRows
private theorem box20987_2_gram28_run0_eq : (box20987_2_gram26_right.bind (run row20987Orientation.signs 22 0x879598758573753297b19871537187b0b13097b591b58073b53275327032537187b032b0b370b27071407320)) = box20987_2_gram28_run0 := by decide +kernel

private theorem box20987_2_gram28_run : box20987_2_gram26_right.bind (run row20987Orientation.signs 22 0x879598758573753297b19871537187b0b13097b591b58073b53275327032537187b032b0b370b27071407320) = box20987_2_gram28_run0 :=
  box20987_2_gram28_run0_eq

def box20987_2_gram28 : Tree 12 := .close 22 0x879598758573753297b19871537187b0b13097b591b58073b53275327032537187b032b0b370b27071407320
private theorem box20987_2_gram28_checked : box20987_2_gram28.checkToFrom row20987Orientation.signs (fun _ => false) box20987_2_gram26_right = true :=
  Tree.checkToFrom_close_eq box20987_2_gram28_run (by decide +kernel)

def box20987_2_gram26 : Tree 12 := .split 64 0xa7b8a486a386a76487b086b084b0b640a48680737532b681806187b086b0b4707364817380737032b681806187b086b032b0b370b270b640764071407364817380737032b681806187b086b032b0b470b270b64076407140b130736480b3b273703280617640b34032b0b470b370b273703286b186b032b0b670b370b270b130 0 7 (121141309541236) box20987_2_gram27 box20987_2_gram28
private theorem box20987_2_gram26_checked : box20987_2_gram26.checkToFrom row20987Orientation.signs (fun _ => false) box20987_2_gram25_left = true :=
  Tree.checkToFrom_split_eq box20987_2_gram26_run box20987_2_gram26_left_eq box20987_2_gram26_right_eq box20987_2_gram27_checked box20987_2_gram28_checked

private def box20987_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_2_gram25_right.bind (run row20987Orientation.signs 32 0xa873a753a543a76276327532547132607640714063a853a7a387a375a2847364a783a5738273a7627532703287b184b032b0b470b2704270a460a260b160a74076407140b130b387a386a375a084a7647364a783a083b273817380737532703287b1b6818261806186b084b082b032b0b470b270b160b6407640b3407140b1302130b387a486a386a3647364b27381738073703287b1b681806186b084b032b0b470b160b6407640b3407140b130b387a48673648673b27381738073703287b1b681806186b084b032b0b470b370b270b6407640b3407140b13081738073703287b1806187b032b0b470b370b270b460b160b130))).map Grid.toRows)
private def box20987_2_gram29_run0 : Option (Grid 12) := box20987_2_gram29_run0Rows.map Grid.ofRows
private theorem box20987_2_gram29_run0_eq : (box20987_2_gram25_right.bind (run row20987Orientation.signs 32 0xa873a753a543a76276327532547132607640714063a853a7a387a375a2847364a783a5738273a7627532703287b184b032b0b470b2704270a460a260b160a74076407140b130b387a386a375a084a7647364a783a083b273817380737532703287b1b6818261806186b084b082b032b0b470b270b160b6407640b3407140b1302130b387a486a386a3647364b27381738073703287b1b681806186b084b032b0b470b160b6407640b3407140b130b387a48673648673b27381738073703287b1b681806186b084b032b0b470b370b270b6407640b3407140b13081738073703287b1806187b032b0b470b370b270b460b160b130)) = box20987_2_gram29_run0 := by decide +kernel

private def box20987_2_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_2_gram29_run0.bind (run row20987Orientation.signs 32 0xa873a753a543a76276327532547132607640714063a853a7a387a375a2847364a783a5738273a7627532703287b184b032b0b470b2704270a460a260b160a74076407140b130b387a386a375a084a7647364a783a083b273817380737532703287b1b6818261806186b084b082b032b0b470b270b160b6407640b3407140b1302130b387a486a386a3647364b27381738073703287b1b681806186b084b032b0b470b160b6407640b3407140b130b387a4867364))).map Grid.toRows)
private def box20987_2_gram29_run32 : Option (Grid 12) := box20987_2_gram29_run32Rows.map Grid.ofRows
private theorem box20987_2_gram29_run32_eq : (box20987_2_gram29_run0.bind (run row20987Orientation.signs 32 0xa873a753a543a76276327532547132607640714063a853a7a387a375a2847364a783a5738273a7627532703287b184b032b0b470b2704270a460a260b160a74076407140b130b387a386a375a084a7647364a783a083b273817380737532703287b1b6818261806186b084b082b032b0b470b270b160b6407640b3407140b1302130b387a486a386a3647364b27381738073703287b1b681806186b084b032b0b470b160b6407640b3407140b130b387a4867364)) = box20987_2_gram29_run32 := by decide +kernel

private def box20987_2_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_2_gram29_run32.bind (run row20987Orientation.signs 32 0xa873a753a543a76276327532547132607640714063a853a7a387a375a2847364a783a5738273a7627532703287b184b032b0b470b2704270a460a260b160a74076407140b130b387a386a375a084a7647364a783a083b273817380737532703287b1b6818261806186b084b082b032b0b470b270))).map Grid.toRows)
private def box20987_2_gram29_run64 : Option (Grid 12) := box20987_2_gram29_run64Rows.map Grid.ofRows
private theorem box20987_2_gram29_run64_eq : (box20987_2_gram29_run32.bind (run row20987Orientation.signs 32 0xa873a753a543a76276327532547132607640714063a853a7a387a375a2847364a783a5738273a7627532703287b184b032b0b470b2704270a460a260b160a74076407140b130b387a386a375a084a7647364a783a083b273817380737532703287b1b6818261806186b084b082b032b0b470b270)) = box20987_2_gram29_run64 := by decide +kernel

private def box20987_2_gram29_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_2_gram29_run64.bind (run row20987Orientation.signs 26 0xa873a753a543a76276327532547132607640714063a853a7a387a375a2847364a783a5738273a7627532703287b184b032b0b470))).map Grid.toRows)
private def box20987_2_gram29_run96 : Option (Grid 12) := box20987_2_gram29_run96Rows.map Grid.ofRows
private theorem box20987_2_gram29_run96_eq : (box20987_2_gram29_run64.bind (run row20987Orientation.signs 26 0xa873a753a543a76276327532547132607640714063a853a7a387a375a2847364a783a5738273a7627532703287b184b032b0b470)) = box20987_2_gram29_run96 := by decide +kernel

private theorem box20987_2_gram29_run : box20987_2_gram25_right.bind (run row20987Orientation.signs 122 0xa873a753a543a76276327532547132607640714063a853a7a387a375a2847364a783a5738273a7627532703287b184b032b0b470b2704270a460a260b160a74076407140b130b387a386a375a084a7647364a783a083b273817380737532703287b1b6818261806186b084b082b032b0b470b270b160b6407640b3407140b1302130b387a486a386a3647364b27381738073703287b1b681806186b084b032b0b470b160b6407640b3407140b130b387a48673648673b27381738073703287b1b681806186b084b032b0b470b370b270b6407640b3407140b13081738073703287b1806187b032b0b470b370b270b460b160b130) = box20987_2_gram29_run96 :=
  run_from_eq row20987Orientation.signs 32 90 0xa873a753a543a76276327532547132607640714063a853a7a387a375a2847364a783a5738273a7627532703287b184b032b0b470b2704270a460a260b160a74076407140b130b387a386a375a084a7647364a783a083b273817380737532703287b1b6818261806186b084b082b032b0b470b270b160b6407640b3407140b1302130b387a486a386a3647364b27381738073703287b1b681806186b084b032b0b470b160b6407640b3407140b130b387a48673648673b27381738073703287b1b681806186b084b032b0b470b370b270b6407640b3407140b13081738073703287b1806187b032b0b470b370b270b460b160b130 box20987_2_gram29_run0_eq (run_from_eq row20987Orientation.signs 32 58 0xa873a753a543a76276327532547132607640714063a853a7a387a375a2847364a783a5738273a7627532703287b184b032b0b470b2704270a460a260b160a74076407140b130b387a386a375a084a7647364a783a083b273817380737532703287b1b6818261806186b084b082b032b0b470b270b160b6407640b3407140b1302130b387a486a386a3647364b27381738073703287b1b681806186b084b032b0b470b160b6407640b3407140b130b387a4867364 box20987_2_gram29_run32_eq (run_from_eq row20987Orientation.signs 32 26 0xa873a753a543a76276327532547132607640714063a853a7a387a375a2847364a783a5738273a7627532703287b184b032b0b470b2704270a460a260b160a74076407140b130b387a386a375a084a7647364a783a083b273817380737532703287b1b6818261806186b084b082b032b0b470b270 box20987_2_gram29_run64_eq (box20987_2_gram29_run96_eq)))

def box20987_2_gram29 : Tree 12 := .close 122 0xa873a753a543a76276327532547132607640714063a853a7a387a375a2847364a783a5738273a7627532703287b184b032b0b470b2704270a460a260b160a74076407140b130b387a386a375a084a7647364a783a083b273817380737532703287b1b6818261806186b084b082b032b0b470b270b160b6407640b3407140b1302130b387a486a386a3647364b27381738073703287b1b681806186b084b032b0b470b160b6407640b3407140b130b387a48673648673b27381738073703287b1b681806186b084b032b0b470b370b270b6407640b3407140b13081738073703287b1806187b032b0b470b370b270b460b160b130
private theorem box20987_2_gram29_checked : box20987_2_gram29.checkToFrom row20987Orientation.signs (fun _ => false) box20987_2_gram25_right = true :=
  Tree.checkToFrom_close_eq box20987_2_gram29_run (by decide +kernel)

def box20987_2_gram25 : Tree 12 := .split 32 0x714073647032b670b3703270b46076407032b6703270713042107364217384638643a06276406340714061402130736460727640607270323270764073407320 0 11 (114465828307671) box20987_2_gram26 box20987_2_gram29
private theorem box20987_2_gram25_checked : box20987_2_gram25.checkToFrom row20987Orientation.signs (fun _ => false) box20987_2_gram23_right = true :=
  Tree.checkToFrom_split_eq box20987_2_gram25_run box20987_2_gram25_left_eq box20987_2_gram25_right_eq box20987_2_gram26_checked box20987_2_gram29_checked

def box20987_2_gram23 : Tree 12 := .split 2 0xb672b270 0 7 (109817398433161) box20987_2_gram24 box20987_2_gram25
private theorem box20987_2_gram23_checked : box20987_2_gram23.checkToFrom row20987Orientation.signs (fun _ => false) box20987_2_gram17_right = true :=
  Tree.checkToFrom_split_eq box20987_2_gram23_run box20987_2_gram23_left_eq box20987_2_gram23_right_eq box20987_2_gram24_checked box20987_2_gram25_checked

def box20987_2_gram17 : Tree 12 := .split 1 0x7640 0 11 (96379755797343) box20987_2_gram18 box20987_2_gram23
private theorem box20987_2_gram17_checked : box20987_2_gram17.checkToFrom row20987Orientation.signs (fun _ => false) box20987_2_gram15_right = true :=
  Tree.checkToFrom_split_eq box20987_2_gram17_run box20987_2_gram17_left_eq box20987_2_gram17_right_eq box20987_2_gram18_checked box20987_2_gram23_checked

def box20987_2_gram15 : Tree 12 := .split 0 0x0 0 7 (85750018989752) box20987_2_gram16 box20987_2_gram17
theorem box20987_2_gram15_checked : box20987_2_gram15.checkToFrom row20987Orientation.signs (fun _ => false) box20987_2_gram14_left = true :=
  Tree.checkToFrom_split_eq box20987_2_gram15_run box20987_2_gram15_left_eq box20987_2_gram15_right_eq box20987_2_gram16_checked box20987_2_gram17_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
