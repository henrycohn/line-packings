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
private theorem box20987_1_gram15_run : box20987_1_gram14_left.bind (run row20987Orientation.signs 0 0x0) = box20987_1_gram14_left :=
  run_from_zero row20987Orientation.signs 0 box20987_1_gram14_left

private def box20987_1_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_1_gram14_left 0 0 0 7 (87636870130597) false).map Grid.toRows)
private def box20987_1_gram15_left : Option (Grid 12) := box20987_1_gram15_leftRows.map Grid.ofRows
private theorem box20987_1_gram15_left_eq : splitChild? row20987Orientation.signs box20987_1_gram14_left 0 0 0 7 (87636870130597) false = box20987_1_gram15_left := by decide +kernel

private def box20987_1_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_1_gram14_left 0 0 0 7 (87636870130597) true).map Grid.toRows)
private def box20987_1_gram15_right : Option (Grid 12) := box20987_1_gram15_rightRows.map Grid.ofRows
private theorem box20987_1_gram15_right_eq : splitChild? row20987Orientation.signs box20987_1_gram14_left 0 0 0 7 (87636870130597) true = box20987_1_gram15_right := by decide +kernel

private def box20987_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_1_gram15_left.bind (run row20987Orientation.signs 5 0x75317540734071407130))).map Grid.toRows)
private def box20987_1_gram16_run0 : Option (Grid 12) := box20987_1_gram16_run0Rows.map Grid.ofRows
private theorem box20987_1_gram16_run0_eq : (box20987_1_gram15_left.bind (run row20987Orientation.signs 5 0x75317540734071407130)) = box20987_1_gram16_run0 := by decide +kernel

private theorem box20987_1_gram16_run : box20987_1_gram15_left.bind (run row20987Orientation.signs 5 0x75317540734071407130) = box20987_1_gram16_run0 :=
  box20987_1_gram16_run0_eq

def box20987_1_gram16 : Tree 12 := .close 5 0x75317540734071407130
private theorem box20987_1_gram16_checked : box20987_1_gram16.checkToFrom row20987Orientation.signs (fun _ => false) box20987_1_gram15_left = true :=
  Tree.checkToFrom_close_eq box20987_1_gram16_run (by decide +kernel)

private def box20987_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_1_gram15_right.bind (run row20987Orientation.signs 2 0xb672b270))).map Grid.toRows)
private def box20987_1_gram17_run0 : Option (Grid 12) := box20987_1_gram17_run0Rows.map Grid.ofRows
private theorem box20987_1_gram17_run0_eq : (box20987_1_gram15_right.bind (run row20987Orientation.signs 2 0xb672b270)) = box20987_1_gram17_run0 := by decide +kernel

private theorem box20987_1_gram17_run : box20987_1_gram15_right.bind (run row20987Orientation.signs 2 0xb672b270) = box20987_1_gram17_run0 :=
  box20987_1_gram17_run0_eq

private def box20987_1_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_1_gram17_run0 0 0 0 11 (96471901515595) false).map Grid.toRows)
private def box20987_1_gram17_left : Option (Grid 12) := box20987_1_gram17_leftRows.map Grid.ofRows
private theorem box20987_1_gram17_left_eq : splitChild? row20987Orientation.signs box20987_1_gram17_run0 0 0 0 11 (96471901515595) false = box20987_1_gram17_left := by decide +kernel

private def box20987_1_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_1_gram17_run0 0 0 0 11 (96471901515595) true).map Grid.toRows)
private def box20987_1_gram17_right : Option (Grid 12) := box20987_1_gram17_rightRows.map Grid.ofRows
private theorem box20987_1_gram17_right_eq : splitChild? row20987Orientation.signs box20987_1_gram17_run0 0 0 0 11 (96471901515595) true = box20987_1_gram17_right := by decide +kernel

private theorem box20987_1_gram18_run : box20987_1_gram17_left.bind (run row20987Orientation.signs 0 0x0) = box20987_1_gram17_left :=
  run_from_zero row20987Orientation.signs 0 box20987_1_gram17_left

private def box20987_1_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_1_gram17_left 0 0 0 7 (110991689745164) false).map Grid.toRows)
private def box20987_1_gram18_left : Option (Grid 12) := box20987_1_gram18_leftRows.map Grid.ofRows
private theorem box20987_1_gram18_left_eq : splitChild? row20987Orientation.signs box20987_1_gram17_left 0 0 0 7 (110991689745164) false = box20987_1_gram18_left := by decide +kernel

private def box20987_1_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_1_gram17_left 0 0 0 7 (110991689745164) true).map Grid.toRows)
private def box20987_1_gram18_right : Option (Grid 12) := box20987_1_gram18_rightRows.map Grid.ofRows
private theorem box20987_1_gram18_right_eq : splitChild? row20987Orientation.signs box20987_1_gram17_left 0 0 0 7 (110991689745164) true = box20987_1_gram18_right := by decide +kernel

private def box20987_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_1_gram18_left.bind (run row20987Orientation.signs 32 0x817687959875857386438143637275329871537187b084b0327076407140614097b591b5b57473547154705480b3846363726072605253718061b4705470b3707640b5406540b3406340614050747354715470546052867187b06570b47054707540b430b1306574507480b37532547153717541b37032707640734071407130))).map Grid.toRows)
private def box20987_1_gram19_run0 : Option (Grid 12) := box20987_1_gram19_run0Rows.map Grid.ofRows
private theorem box20987_1_gram19_run0_eq : (box20987_1_gram18_left.bind (run row20987Orientation.signs 32 0x817687959875857386438143637275329871537187b084b0327076407140614097b591b5b57473547154705480b3846363726072605253718061b4705470b3707640b5406540b3406340614050747354715470546052867187b06570b47054707540b430b1306574507480b37532547153717541b37032707640734071407130)) = box20987_1_gram19_run0 := by decide +kernel

private def box20987_1_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_1_gram19_run0.bind (run row20987Orientation.signs 32 0x817687959875857386438143637275329871537187b084b0327076407140614097b591b5b57473547154705480b3846363726072605253718061b4705470b370))).map Grid.toRows)
private def box20987_1_gram19_run32 : Option (Grid 12) := box20987_1_gram19_run32Rows.map Grid.ofRows
private theorem box20987_1_gram19_run32_eq : (box20987_1_gram19_run0.bind (run row20987Orientation.signs 32 0x817687959875857386438143637275329871537187b084b0327076407140614097b591b5b57473547154705480b3846363726072605253718061b4705470b370)) = box20987_1_gram19_run32 := by decide +kernel

private theorem box20987_1_gram19_run : box20987_1_gram18_left.bind (run row20987Orientation.signs 64 0x817687959875857386438143637275329871537187b084b0327076407140614097b591b5b57473547154705480b3846363726072605253718061b4705470b3707640b5406540b3406340614050747354715470546052867187b06570b47054707540b430b1306574507480b37532547153717541b37032707640734071407130) = box20987_1_gram19_run32 :=
  run_from_eq row20987Orientation.signs 32 32 0x817687959875857386438143637275329871537187b084b0327076407140614097b591b5b57473547154705480b3846363726072605253718061b4705470b3707640b5406540b3406340614050747354715470546052867187b06570b47054707540b430b1306574507480b37532547153717541b37032707640734071407130 box20987_1_gram19_run0_eq (box20987_1_gram19_run32_eq)

def box20987_1_gram19 : Tree 12 := .close 64 0x817687959875857386438143637275329871537187b084b0327076407140614097b591b5b57473547154705480b3846363726072605253718061b4705470b3707640b5406540b3406340614050747354715470546052867187b06570b47054707540b430b1306574507480b37532547153717541b37032707640734071407130
private theorem box20987_1_gram19_checked : box20987_1_gram19.checkToFrom row20987Orientation.signs (fun _ => false) box20987_1_gram18_left = true :=
  Tree.checkToFrom_close_eq box20987_1_gram19_run (by decide +kernel)

private def box20987_1_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_1_gram18_right.bind (run row20987Orientation.signs 21 0x8061b470b370b4606340714061407130736482736072b670764063406072703232b0b370b27076407320))).map Grid.toRows)
private def box20987_1_gram20_run0 : Option (Grid 12) := box20987_1_gram20_run0Rows.map Grid.ofRows
private theorem box20987_1_gram20_run0_eq : (box20987_1_gram18_right.bind (run row20987Orientation.signs 21 0x8061b470b370b4606340714061407130736482736072b670764063406072703232b0b370b27076407320)) = box20987_1_gram20_run0 := by decide +kernel

private theorem box20987_1_gram20_run : box20987_1_gram18_right.bind (run row20987Orientation.signs 21 0x8061b470b370b4606340714061407130736482736072b670764063406072703232b0b370b27076407320) = box20987_1_gram20_run0 :=
  box20987_1_gram20_run0_eq

private def box20987_1_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_1_gram20_run0 0 0 0 11 (78462759276131) false).map Grid.toRows)
private def box20987_1_gram20_left : Option (Grid 12) := box20987_1_gram20_leftRows.map Grid.ofRows
private theorem box20987_1_gram20_left_eq : splitChild? row20987Orientation.signs box20987_1_gram20_run0 0 0 0 11 (78462759276131) false = box20987_1_gram20_left := by decide +kernel

private def box20987_1_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_1_gram20_run0 0 0 0 11 (78462759276131) true).map Grid.toRows)
private def box20987_1_gram20_right : Option (Grid 12) := box20987_1_gram20_rightRows.map Grid.ofRows
private theorem box20987_1_gram20_right_eq : splitChild? row20987Orientation.signs box20987_1_gram20_run0 0 0 0 11 (78462759276131) true = box20987_1_gram20_right := by decide +kernel

private def box20987_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_1_gram20_left.bind (run row20987Orientation.signs 32 0x51b991b79753b532753297b1934132b0b13093b891b57364b53294b1987187b0b2707640714097b591b5917580b3b573b273b5327532703232b0b370b270b340b140b130))).map Grid.toRows)
private def box20987_1_gram21_run0 : Option (Grid 12) := box20987_1_gram21_run0Rows.map Grid.ofRows
private theorem box20987_1_gram21_run0_eq : (box20987_1_gram20_left.bind (run row20987Orientation.signs 32 0x51b991b79753b532753297b1934132b0b13093b891b57364b53294b1987187b0b2707640714097b591b5917580b3b573b273b5327532703232b0b370b270b340b140b130)) = box20987_1_gram21_run0 := by decide +kernel

private def box20987_1_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_1_gram21_run0.bind (run row20987Orientation.signs 2 0x51b991b7))).map Grid.toRows)
private def box20987_1_gram21_run32 : Option (Grid 12) := box20987_1_gram21_run32Rows.map Grid.ofRows
private theorem box20987_1_gram21_run32_eq : (box20987_1_gram21_run0.bind (run row20987Orientation.signs 2 0x51b991b7)) = box20987_1_gram21_run32 := by decide +kernel

private theorem box20987_1_gram21_run : box20987_1_gram20_left.bind (run row20987Orientation.signs 34 0x51b991b79753b532753297b1934132b0b13093b891b57364b53294b1987187b0b2707640714097b591b5917580b3b573b273b5327532703232b0b370b270b340b140b130) = box20987_1_gram21_run32 :=
  run_from_eq row20987Orientation.signs 32 2 0x51b991b79753b532753297b1934132b0b13093b891b57364b53294b1987187b0b2707640714097b591b5917580b3b573b273b5327532703232b0b370b270b340b140b130 box20987_1_gram21_run0_eq (box20987_1_gram21_run32_eq)

def box20987_1_gram21 : Tree 12 := .close 34 0x51b991b79753b532753297b1934132b0b13093b891b57364b53294b1987187b0b2707640714097b591b5917580b3b573b273b5327532703232b0b370b270b340b140b130
private theorem box20987_1_gram21_checked : box20987_1_gram21.checkToFrom row20987Orientation.signs (fun _ => false) box20987_1_gram20_left = true :=
  Tree.checkToFrom_close_eq box20987_1_gram21_run (by decide +kernel)

private def box20987_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_1_gram20_right.bind (run row20987Orientation.signs 32 0x54b994b79753b532753294b1547132b0b470b2707140b13093b893b791b57364b573b273b382b5327532703297b18261982186b082b032b0b370b270b6407640b340b130213091b592759175736480b3b573b2732173b53275327032826186b032b0b470b370b270b6407640b3407140b130213080b3b273703232b0b470b370b270))).map Grid.toRows)
private def box20987_1_gram22_run0 : Option (Grid 12) := box20987_1_gram22_run0Rows.map Grid.ofRows
private theorem box20987_1_gram22_run0_eq : (box20987_1_gram20_right.bind (run row20987Orientation.signs 32 0x54b994b79753b532753294b1547132b0b470b2707140b13093b893b791b57364b573b273b382b5327532703297b18261982186b082b032b0b370b270b6407640b340b130213091b592759175736480b3b573b2732173b53275327032826186b032b0b470b370b270b6407640b3407140b130213080b3b273703232b0b470b370b270)) = box20987_1_gram22_run0 := by decide +kernel

private def box20987_1_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_1_gram22_run0.bind (run row20987Orientation.signs 32 0x54b994b79753b532753294b1547132b0b470b2707140b13093b893b791b57364b573b273b382b5327532703297b18261982186b082b032b0b370b270b6407640b340))).map Grid.toRows)
private def box20987_1_gram22_run32 : Option (Grid 12) := box20987_1_gram22_run32Rows.map Grid.ofRows
private theorem box20987_1_gram22_run32_eq : (box20987_1_gram22_run0.bind (run row20987Orientation.signs 32 0x54b994b79753b532753294b1547132b0b470b2707140b13093b893b791b57364b573b273b382b5327532703297b18261982186b082b032b0b370b270b6407640b340)) = box20987_1_gram22_run32 := by decide +kernel

private def box20987_1_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_1_gram22_run32.bind (run row20987Orientation.signs 1 0x54b9))).map Grid.toRows)
private def box20987_1_gram22_run64 : Option (Grid 12) := box20987_1_gram22_run64Rows.map Grid.ofRows
private theorem box20987_1_gram22_run64_eq : (box20987_1_gram22_run32.bind (run row20987Orientation.signs 1 0x54b9)) = box20987_1_gram22_run64 := by decide +kernel

private theorem box20987_1_gram22_run : box20987_1_gram20_right.bind (run row20987Orientation.signs 65 0x54b994b79753b532753294b1547132b0b470b2707140b13093b893b791b57364b573b273b382b5327532703297b18261982186b082b032b0b370b270b6407640b340b130213091b592759175736480b3b573b2732173b53275327032826186b032b0b470b370b270b6407640b3407140b130213080b3b273703232b0b470b370b270) = box20987_1_gram22_run64 :=
  run_from_eq row20987Orientation.signs 32 33 0x54b994b79753b532753294b1547132b0b470b2707140b13093b893b791b57364b573b273b382b5327532703297b18261982186b082b032b0b370b270b6407640b340b130213091b592759175736480b3b573b2732173b53275327032826186b032b0b470b370b270b6407640b3407140b130213080b3b273703232b0b470b370b270 box20987_1_gram22_run0_eq (run_from_eq row20987Orientation.signs 32 1 0x54b994b79753b532753294b1547132b0b470b2707140b13093b893b791b57364b573b273b382b5327532703297b18261982186b082b032b0b370b270b6407640b340 box20987_1_gram22_run32_eq (box20987_1_gram22_run64_eq))

def box20987_1_gram22 : Tree 12 := .close 65 0x54b994b79753b532753294b1547132b0b470b2707140b13093b893b791b57364b573b273b382b5327532703297b18261982186b082b032b0b370b270b6407640b340b130213091b592759175736480b3b573b2732173b53275327032826186b032b0b470b370b270b6407640b3407140b130213080b3b273703232b0b470b370b270
private theorem box20987_1_gram22_checked : box20987_1_gram22.checkToFrom row20987Orientation.signs (fun _ => false) box20987_1_gram20_right = true :=
  Tree.checkToFrom_close_eq box20987_1_gram22_run (by decide +kernel)

def box20987_1_gram20 : Tree 12 := .split 21 0x8061b470b370b4606340714061407130736482736072b670764063406072703232b0b370b27076407320 0 11 (78462759276131) box20987_1_gram21 box20987_1_gram22
private theorem box20987_1_gram20_checked : box20987_1_gram20.checkToFrom row20987Orientation.signs (fun _ => false) box20987_1_gram18_right = true :=
  Tree.checkToFrom_split_eq box20987_1_gram20_run box20987_1_gram20_left_eq box20987_1_gram20_right_eq box20987_1_gram21_checked box20987_1_gram22_checked

def box20987_1_gram18 : Tree 12 := .split 0 0x0 0 7 (110991689745164) box20987_1_gram19 box20987_1_gram20
private theorem box20987_1_gram18_checked : box20987_1_gram18.checkToFrom row20987Orientation.signs (fun _ => false) box20987_1_gram17_left = true :=
  Tree.checkToFrom_split_eq box20987_1_gram18_run box20987_1_gram18_left_eq box20987_1_gram18_right_eq box20987_1_gram19_checked box20987_1_gram20_checked

private def box20987_1_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_1_gram17_right.bind (run row20987Orientation.signs 3 0xb672b270b340))).map Grid.toRows)
private def box20987_1_gram23_run0 : Option (Grid 12) := box20987_1_gram23_run0Rows.map Grid.ofRows
private theorem box20987_1_gram23_run0_eq : (box20987_1_gram17_right.bind (run row20987Orientation.signs 3 0xb672b270b340)) = box20987_1_gram23_run0 := by decide +kernel

private theorem box20987_1_gram23_run : box20987_1_gram17_right.bind (run row20987Orientation.signs 3 0xb672b270b340) = box20987_1_gram23_run0 :=
  box20987_1_gram23_run0_eq

private def box20987_1_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_1_gram23_run0 0 0 0 7 (110991689745164) false).map Grid.toRows)
private def box20987_1_gram23_left : Option (Grid 12) := box20987_1_gram23_leftRows.map Grid.ofRows
private theorem box20987_1_gram23_left_eq : splitChild? row20987Orientation.signs box20987_1_gram23_run0 0 0 0 7 (110991689745164) false = box20987_1_gram23_left := by decide +kernel

private def box20987_1_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_1_gram23_run0 0 0 0 7 (110991689745164) true).map Grid.toRows)
private def box20987_1_gram23_right : Option (Grid 12) := box20987_1_gram23_rightRows.map Grid.ofRows
private theorem box20987_1_gram23_right_eq : splitChild? row20987Orientation.signs box20987_1_gram23_run0 0 0 0 7 (110991689745164) true = box20987_1_gram23_right := by decide +kernel

private def box20987_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_1_gram23_left.bind (run row20987Orientation.signs 32 0xb08480748054845387b084b0b47053b885a6b4756574705486738573807365436372b5715371806187b086b0b67054707640b540b3406340b1407140614050747354715470548043605284b06570b4705470754054106574507480b3b4738073846360727532547153717541b37032707640734071407130))).map Grid.toRows)
private def box20987_1_gram24_run0 : Option (Grid 12) := box20987_1_gram24_run0Rows.map Grid.ofRows
private theorem box20987_1_gram24_run0_eq : (box20987_1_gram23_left.bind (run row20987Orientation.signs 32 0xb08480748054845387b084b0b47053b885a6b4756574705486738573807365436372b5715371806187b086b0b67054707640b540b3406340b1407140614050747354715470548043605284b06570b4705470754054106574507480b3b4738073846360727532547153717541b37032707640734071407130)) = box20987_1_gram24_run0 := by decide +kernel

private def box20987_1_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_1_gram24_run0.bind (run row20987Orientation.signs 28 0xb08480748054845387b084b0b47053b885a6b4756574705486738573807365436372b5715371806187b086b0b67054707640b540b3406340))).map Grid.toRows)
private def box20987_1_gram24_run32 : Option (Grid 12) := box20987_1_gram24_run32Rows.map Grid.ofRows
private theorem box20987_1_gram24_run32_eq : (box20987_1_gram24_run0.bind (run row20987Orientation.signs 28 0xb08480748054845387b084b0b47053b885a6b4756574705486738573807365436372b5715371806187b086b0b67054707640b540b3406340)) = box20987_1_gram24_run32 := by decide +kernel

private theorem box20987_1_gram24_run : box20987_1_gram23_left.bind (run row20987Orientation.signs 60 0xb08480748054845387b084b0b47053b885a6b4756574705486738573807365436372b5715371806187b086b0b67054707640b540b3406340b1407140614050747354715470548043605284b06570b4705470754054106574507480b3b4738073846360727532547153717541b37032707640734071407130) = box20987_1_gram24_run32 :=
  run_from_eq row20987Orientation.signs 32 28 0xb08480748054845387b084b0b47053b885a6b4756574705486738573807365436372b5715371806187b086b0b67054707640b540b3406340b1407140614050747354715470548043605284b06570b4705470754054106574507480b3b4738073846360727532547153717541b37032707640734071407130 box20987_1_gram24_run0_eq (box20987_1_gram24_run32_eq)

def box20987_1_gram24 : Tree 12 := .close 60 0xb08480748054845387b084b0b47053b885a6b4756574705486738573807365436372b5715371806187b086b0b67054707640b540b3406340b1407140614050747354715470548043605284b06570b4705470754054106574507480b3b4738073846360727532547153717541b37032707640734071407130
private theorem box20987_1_gram24_checked : box20987_1_gram24.checkToFrom row20987Orientation.signs (fun _ => false) box20987_1_gram23_left = true :=
  Tree.checkToFrom_close_eq box20987_1_gram24_run (by decide +kernel)

private def box20987_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_1_gram23_right.bind (run row20987Orientation.signs 30 0x70327364b27384638643a062b3703270b46076406340714061407130736460727032b670327076406340421021736072703232707640734071407320))).map Grid.toRows)
private def box20987_1_gram25_run0 : Option (Grid 12) := box20987_1_gram25_run0Rows.map Grid.ofRows
private theorem box20987_1_gram25_run0_eq : (box20987_1_gram23_right.bind (run row20987Orientation.signs 30 0x70327364b27384638643a062b3703270b46076406340714061407130736460727032b670327076406340421021736072703232707640734071407320)) = box20987_1_gram25_run0 := by decide +kernel

private theorem box20987_1_gram25_run : box20987_1_gram23_right.bind (run row20987Orientation.signs 30 0x70327364b27384638643a062b3703270b46076406340714061407130736460727032b670327076406340421021736072703232707640734071407320) = box20987_1_gram25_run0 :=
  box20987_1_gram25_run0_eq

private def box20987_1_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_1_gram25_run0 0 0 0 11 (114481043755059) false).map Grid.toRows)
private def box20987_1_gram25_left : Option (Grid 12) := box20987_1_gram25_leftRows.map Grid.ofRows
private theorem box20987_1_gram25_left_eq : splitChild? row20987Orientation.signs box20987_1_gram25_run0 0 0 0 11 (114481043755059) false = box20987_1_gram25_left := by decide +kernel

private def box20987_1_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_1_gram25_run0 0 0 0 11 (114481043755059) true).map Grid.toRows)
private def box20987_1_gram25_right : Option (Grid 12) := box20987_1_gram25_rightRows.map Grid.ofRows
private theorem box20987_1_gram25_right_eq : splitChild? row20987Orientation.signs box20987_1_gram25_run0 0 0 0 11 (114481043755059) true = box20987_1_gram25_right := by decide +kernel

private def box20987_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_1_gram25_left.bind (run row20987Orientation.signs 32 0xa376a375a5747364a783a7627532547187b032b0b270a46076407140a386a375a284a0847364b27382738043b382a762753270328261806187b086b084b032b0b470b2704270a460a260a740b6407640b340a0847364a083b273817321738043b3827032b6818261806187b086b084b082b032b0b470b3707640b3407140b1302130a486a386a3647364b2738173217380437032b681806187b086b084b032b0b470b370b270b6407640b3407140b130a486736480b3b2738173703287b1b681806186b032b0b470b370b270b6407640b3407140b130b2738073703287b187b032b0b470b370b270b130))).map Grid.toRows)
private def box20987_1_gram26_run0 : Option (Grid 12) := box20987_1_gram26_run0Rows.map Grid.ofRows
private theorem box20987_1_gram26_run0_eq : (box20987_1_gram25_left.bind (run row20987Orientation.signs 32 0xa376a375a5747364a783a7627532547187b032b0b270a46076407140a386a375a284a0847364b27382738043b382a762753270328261806187b086b084b032b0b470b2704270a460a260a740b6407640b340a0847364a083b273817321738043b3827032b6818261806187b086b084b082b032b0b470b3707640b3407140b1302130a486a386a3647364b2738173217380437032b681806187b086b084b032b0b470b370b270b6407640b3407140b130a486736480b3b2738173703287b1b681806186b032b0b470b370b270b6407640b3407140b130b2738073703287b187b032b0b470b370b270b130)) = box20987_1_gram26_run0 := by decide +kernel

private def box20987_1_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_1_gram26_run0.bind (run row20987Orientation.signs 32 0xa376a375a5747364a783a7627532547187b032b0b270a46076407140a386a375a284a0847364b27382738043b382a762753270328261806187b086b084b032b0b470b2704270a460a260a740b6407640b340a0847364a083b273817321738043b3827032b6818261806187b086b084b082b032b0b470b3707640b3407140b1302130a486a386a3647364b2738173217380437032b681806187b086b084b032b0b470b370b270b6407640))).map Grid.toRows)
private def box20987_1_gram26_run32 : Option (Grid 12) := box20987_1_gram26_run32Rows.map Grid.ofRows
private theorem box20987_1_gram26_run32_eq : (box20987_1_gram26_run0.bind (run row20987Orientation.signs 32 0xa376a375a5747364a783a7627532547187b032b0b270a46076407140a386a375a284a0847364b27382738043b382a762753270328261806187b086b084b032b0b470b2704270a460a260a740b6407640b340a0847364a083b273817321738043b3827032b6818261806187b086b084b082b032b0b470b3707640b3407140b1302130a486a386a3647364b2738173217380437032b681806187b086b084b032b0b470b370b270b6407640)) = box20987_1_gram26_run32 := by decide +kernel

private def box20987_1_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_1_gram26_run32.bind (run row20987Orientation.signs 32 0xa376a375a5747364a783a7627532547187b032b0b270a46076407140a386a375a284a0847364b27382738043b382a762753270328261806187b086b084b032b0b470b2704270a460a260a740b6407640b340a0847364a083b273817321738043b3827032b68182618061))).map Grid.toRows)
private def box20987_1_gram26_run64 : Option (Grid 12) := box20987_1_gram26_run64Rows.map Grid.ofRows
private theorem box20987_1_gram26_run64_eq : (box20987_1_gram26_run32.bind (run row20987Orientation.signs 32 0xa376a375a5747364a783a7627532547187b032b0b270a46076407140a386a375a284a0847364b27382738043b382a762753270328261806187b086b084b032b0b470b2704270a460a260a740b6407640b340a0847364a083b273817321738043b3827032b68182618061)) = box20987_1_gram26_run64 := by decide +kernel

private def box20987_1_gram26_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_1_gram26_run64.bind (run row20987Orientation.signs 21 0xa376a375a5747364a783a7627532547187b032b0b270a46076407140a386a375a284a0847364b2738273))).map Grid.toRows)
private def box20987_1_gram26_run96 : Option (Grid 12) := box20987_1_gram26_run96Rows.map Grid.ofRows
private theorem box20987_1_gram26_run96_eq : (box20987_1_gram26_run64.bind (run row20987Orientation.signs 21 0xa376a375a5747364a783a7627532547187b032b0b270a46076407140a386a375a284a0847364b2738273)) = box20987_1_gram26_run96 := by decide +kernel

private theorem box20987_1_gram26_run : box20987_1_gram25_left.bind (run row20987Orientation.signs 117 0xa376a375a5747364a783a7627532547187b032b0b270a46076407140a386a375a284a0847364b27382738043b382a762753270328261806187b086b084b032b0b470b2704270a460a260a740b6407640b340a0847364a083b273817321738043b3827032b6818261806187b086b084b082b032b0b470b3707640b3407140b1302130a486a386a3647364b2738173217380437032b681806187b086b084b032b0b470b370b270b6407640b3407140b130a486736480b3b2738173703287b1b681806186b032b0b470b370b270b6407640b3407140b130b2738073703287b187b032b0b470b370b270b130) = box20987_1_gram26_run96 :=
  run_from_eq row20987Orientation.signs 32 85 0xa376a375a5747364a783a7627532547187b032b0b270a46076407140a386a375a284a0847364b27382738043b382a762753270328261806187b086b084b032b0b470b2704270a460a260a740b6407640b340a0847364a083b273817321738043b3827032b6818261806187b086b084b082b032b0b470b3707640b3407140b1302130a486a386a3647364b2738173217380437032b681806187b086b084b032b0b470b370b270b6407640b3407140b130a486736480b3b2738173703287b1b681806186b032b0b470b370b270b6407640b3407140b130b2738073703287b187b032b0b470b370b270b130 box20987_1_gram26_run0_eq (run_from_eq row20987Orientation.signs 32 53 0xa376a375a5747364a783a7627532547187b032b0b270a46076407140a386a375a284a0847364b27382738043b382a762753270328261806187b086b084b032b0b470b2704270a460a260a740b6407640b340a0847364a083b273817321738043b3827032b6818261806187b086b084b082b032b0b470b3707640b3407140b1302130a486a386a3647364b2738173217380437032b681806187b086b084b032b0b470b370b270b6407640 box20987_1_gram26_run32_eq (run_from_eq row20987Orientation.signs 32 21 0xa376a375a5747364a783a7627532547187b032b0b270a46076407140a386a375a284a0847364b27382738043b382a762753270328261806187b086b084b032b0b470b2704270a460a260a740b6407640b340a0847364a083b273817321738043b3827032b68182618061 box20987_1_gram26_run64_eq (box20987_1_gram26_run96_eq)))

def box20987_1_gram26 : Tree 12 := .close 117 0xa376a375a5747364a783a7627532547187b032b0b270a46076407140a386a375a284a0847364b27382738043b382a762753270328261806187b086b084b032b0b470b2704270a460a260a740b6407640b340a0847364a083b273817321738043b3827032b6818261806187b086b084b082b032b0b470b3707640b3407140b1302130a486a386a3647364b2738173217380437032b681806187b086b084b032b0b470b370b270b6407640b3407140b130a486736480b3b2738173703287b1b681806186b032b0b470b370b270b6407640b3407140b130b2738073703287b187b032b0b470b370b270b130
private theorem box20987_1_gram26_checked : box20987_1_gram26.checkToFrom row20987Orientation.signs (fun _ => false) box20987_1_gram25_left = true :=
  Tree.checkToFrom_close_eq box20987_1_gram26_run (by decide +kernel)

private def box20987_1_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_1_gram25_right.bind (run row20987Orientation.signs 32 0xa376a785a375a783a5738573a762753287b132b0b160a740b13085b9b387a386a375a284a0847364a783a083b573b2738273817380737532b681826187b086b084b0a486a764a364817321738643804387b1b68184b082b04270b6407640b3407140b1302130a48686738073703287b1806187b086b032b0b670b470b370b270b460b160b130))).map Grid.toRows)
private def box20987_1_gram27_run0 : Option (Grid 12) := box20987_1_gram27_run0Rows.map Grid.ofRows
private theorem box20987_1_gram27_run0_eq : (box20987_1_gram25_right.bind (run row20987Orientation.signs 32 0xa376a785a375a783a5738573a762753287b132b0b160a740b13085b9b387a386a375a284a0847364a783a083b573b2738273817380737532b681826187b086b084b0a486a764a364817321738643804387b1b68184b082b04270b6407640b3407140b1302130a48686738073703287b1806187b086b032b0b670b470b370b270b460b160b130)) = box20987_1_gram27_run0 := by decide +kernel

private def box20987_1_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_1_gram27_run0.bind (run row20987Orientation.signs 32 0xa376a785a375a783a5738573a762753287b132b0b160a740b13085b9b387a386a375a284a0847364a783a083b573b2738273817380737532b681826187b086b084b0a486a764))).map Grid.toRows)
private def box20987_1_gram27_run32 : Option (Grid 12) := box20987_1_gram27_run32Rows.map Grid.ofRows
private theorem box20987_1_gram27_run32_eq : (box20987_1_gram27_run0.bind (run row20987Orientation.signs 32 0xa376a785a375a783a5738573a762753287b132b0b160a740b13085b9b387a386a375a284a0847364a783a083b573b2738273817380737532b681826187b086b084b0a486a764)) = box20987_1_gram27_run32 := by decide +kernel

private def box20987_1_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_1_gram27_run32.bind (run row20987Orientation.signs 3 0xa376a785a375))).map Grid.toRows)
private def box20987_1_gram27_run64 : Option (Grid 12) := box20987_1_gram27_run64Rows.map Grid.ofRows
private theorem box20987_1_gram27_run64_eq : (box20987_1_gram27_run32.bind (run row20987Orientation.signs 3 0xa376a785a375)) = box20987_1_gram27_run64 := by decide +kernel

private theorem box20987_1_gram27_run : box20987_1_gram25_right.bind (run row20987Orientation.signs 67 0xa376a785a375a783a5738573a762753287b132b0b160a740b13085b9b387a386a375a284a0847364a783a083b573b2738273817380737532b681826187b086b084b0a486a764a364817321738643804387b1b68184b082b04270b6407640b3407140b1302130a48686738073703287b1806187b086b032b0b670b470b370b270b460b160b130) = box20987_1_gram27_run64 :=
  run_from_eq row20987Orientation.signs 32 35 0xa376a785a375a783a5738573a762753287b132b0b160a740b13085b9b387a386a375a284a0847364a783a083b573b2738273817380737532b681826187b086b084b0a486a764a364817321738643804387b1b68184b082b04270b6407640b3407140b1302130a48686738073703287b1806187b086b032b0b670b470b370b270b460b160b130 box20987_1_gram27_run0_eq (run_from_eq row20987Orientation.signs 32 3 0xa376a785a375a783a5738573a762753287b132b0b160a740b13085b9b387a386a375a284a0847364a783a083b573b2738273817380737532b681826187b086b084b0a486a764 box20987_1_gram27_run32_eq (box20987_1_gram27_run64_eq))

def box20987_1_gram27 : Tree 12 := .close 67 0xa376a785a375a783a5738573a762753287b132b0b160a740b13085b9b387a386a375a284a0847364a783a083b573b2738273817380737532b681826187b086b084b0a486a764a364817321738643804387b1b68184b082b04270b6407640b3407140b1302130a48686738073703287b1806187b086b032b0b670b470b370b270b460b160b130
private theorem box20987_1_gram27_checked : box20987_1_gram27.checkToFrom row20987Orientation.signs (fun _ => false) box20987_1_gram25_right = true :=
  Tree.checkToFrom_close_eq box20987_1_gram27_run (by decide +kernel)

def box20987_1_gram25 : Tree 12 := .split 30 0x70327364b27384638643a062b3703270b46076406340714061407130736460727032b670327076406340421021736072703232707640734071407320 0 11 (114481043755059) box20987_1_gram26 box20987_1_gram27
private theorem box20987_1_gram25_checked : box20987_1_gram25.checkToFrom row20987Orientation.signs (fun _ => false) box20987_1_gram23_right = true :=
  Tree.checkToFrom_split_eq box20987_1_gram25_run box20987_1_gram25_left_eq box20987_1_gram25_right_eq box20987_1_gram26_checked box20987_1_gram27_checked

def box20987_1_gram23 : Tree 12 := .split 3 0xb672b270b340 0 7 (110991689745164) box20987_1_gram24 box20987_1_gram25
private theorem box20987_1_gram23_checked : box20987_1_gram23.checkToFrom row20987Orientation.signs (fun _ => false) box20987_1_gram17_right = true :=
  Tree.checkToFrom_split_eq box20987_1_gram23_run box20987_1_gram23_left_eq box20987_1_gram23_right_eq box20987_1_gram24_checked box20987_1_gram25_checked

def box20987_1_gram17 : Tree 12 := .split 2 0xb672b270 0 11 (96471901515595) box20987_1_gram18 box20987_1_gram23
private theorem box20987_1_gram17_checked : box20987_1_gram17.checkToFrom row20987Orientation.signs (fun _ => false) box20987_1_gram15_right = true :=
  Tree.checkToFrom_split_eq box20987_1_gram17_run box20987_1_gram17_left_eq box20987_1_gram17_right_eq box20987_1_gram18_checked box20987_1_gram23_checked

def box20987_1_gram15 : Tree 12 := .split 0 0x0 0 7 (87636870130597) box20987_1_gram16 box20987_1_gram17
theorem box20987_1_gram15_checked : box20987_1_gram15.checkToFrom row20987Orientation.signs (fun _ => false) box20987_1_gram14_left = true :=
  Tree.checkToFrom_split_eq box20987_1_gram15_run box20987_1_gram15_left_eq box20987_1_gram15_right_eq box20987_1_gram16_checked box20987_1_gram17_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
