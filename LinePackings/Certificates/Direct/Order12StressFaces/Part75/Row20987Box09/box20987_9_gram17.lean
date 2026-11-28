module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box09.Bounds

/-! # Gram checks for row 20987 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box20987_9_gram17_run : box20987_9_gram16_left.bind (run row20987Orientation.signs 0 0x0) = box20987_9_gram16_left :=
  run_from_zero row20987Orientation.signs 0 box20987_9_gram16_left

private def box20987_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_9_gram16_left 0 0 0 7 (79193942811275) false).map Grid.toRows)
private def box20987_9_gram17_left : Option (Grid 12) := box20987_9_gram17_leftRows.map Grid.ofRows
private theorem box20987_9_gram17_left_eq : splitChild? row20987Orientation.signs box20987_9_gram16_left 0 0 0 7 (79193942811275) false = box20987_9_gram17_left := by decide +kernel

private def box20987_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_9_gram16_left 0 0 0 7 (79193942811275) true).map Grid.toRows)
private def box20987_9_gram17_right : Option (Grid 12) := box20987_9_gram17_rightRows.map Grid.ofRows
private theorem box20987_9_gram17_right_eq : splitChild? row20987Orientation.signs box20987_9_gram16_left 0 0 0 7 (79193942811275) true = box20987_9_gram17_right := by decide +kernel

private def box20987_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_9_gram17_left.bind (run row20987Orientation.signs 3 0x754154707130))).map Grid.toRows)
private def box20987_9_gram18_run0 : Option (Grid 12) := box20987_9_gram18_run0Rows.map Grid.ofRows
private theorem box20987_9_gram18_run0_eq : (box20987_9_gram17_left.bind (run row20987Orientation.signs 3 0x754154707130)) = box20987_9_gram18_run0 := by decide +kernel

private theorem box20987_9_gram18_run : box20987_9_gram17_left.bind (run row20987Orientation.signs 3 0x754154707130) = box20987_9_gram18_run0 :=
  box20987_9_gram18_run0_eq

def box20987_9_gram18 : Tree 12 := .close 3 0x754154707130
private theorem box20987_9_gram18_checked : box20987_9_gram18.checkToFrom row20987Orientation.signs (fun _ => false) box20987_9_gram17_left = true :=
  Tree.checkToFrom_close_eq box20987_9_gram18_run (by decide +kernel)

private def box20987_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_9_gram17_right.bind (run row20987Orientation.signs 2 0x73647640))).map Grid.toRows)
private def box20987_9_gram19_run0 : Option (Grid 12) := box20987_9_gram19_run0Rows.map Grid.ofRows
private theorem box20987_9_gram19_run0_eq : (box20987_9_gram17_right.bind (run row20987Orientation.signs 2 0x73647640)) = box20987_9_gram19_run0 := by decide +kernel

private theorem box20987_9_gram19_run : box20987_9_gram17_right.bind (run row20987Orientation.signs 2 0x73647640) = box20987_9_gram19_run0 :=
  box20987_9_gram19_run0_eq

private def box20987_9_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_9_gram19_run0 0 0 0 11 (101359726989314) false).map Grid.toRows)
private def box20987_9_gram19_left : Option (Grid 12) := box20987_9_gram19_leftRows.map Grid.ofRows
private theorem box20987_9_gram19_left_eq : splitChild? row20987Orientation.signs box20987_9_gram19_run0 0 0 0 11 (101359726989314) false = box20987_9_gram19_left := by decide +kernel

private def box20987_9_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_9_gram19_run0 0 0 0 11 (101359726989314) true).map Grid.toRows)
private def box20987_9_gram19_right : Option (Grid 12) := box20987_9_gram19_rightRows.map Grid.ofRows
private theorem box20987_9_gram19_right_eq : splitChild? row20987Orientation.signs box20987_9_gram19_run0 0 0 0 11 (101359726989314) true = box20987_9_gram19_right := by decide +kernel

private theorem box20987_9_gram20_run : box20987_9_gram19_left.bind (run row20987Orientation.signs 0 0x0) = box20987_9_gram19_left :=
  run_from_zero row20987Orientation.signs 0 box20987_9_gram19_left

private def box20987_9_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_9_gram19_left 0 0 0 7 (105003466240864) false).map Grid.toRows)
private def box20987_9_gram20_left : Option (Grid 12) := box20987_9_gram20_leftRows.map Grid.ofRows
private theorem box20987_9_gram20_left_eq : splitChild? row20987Orientation.signs box20987_9_gram19_left 0 0 0 7 (105003466240864) false = box20987_9_gram20_left := by decide +kernel

private def box20987_9_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_9_gram19_left 0 0 0 7 (105003466240864) true).map Grid.toRows)
private def box20987_9_gram20_right : Option (Grid 12) := box20987_9_gram20_rightRows.map Grid.ofRows
private theorem box20987_9_gram20_right_eq : splitChild? row20987Orientation.signs box20987_9_gram19_left 0 0 0 7 (105003466240864) true = box20987_9_gram20_right := by decide +kernel

private def box20987_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_9_gram20_left.bind (run row20987Orientation.signs 32 0x93b898a6967593756574985473548673857384636543637296b194b19871537187b086b084b0b6705470b370327076406340b14093b797b591b5b47594759175b5747354705480b3807360525371b4705470b370b5407540b140714065745074735471547054654353415041b4705470764075406340b430b13060525471507175416570b370764071407130))).map Grid.toRows)
private def box20987_9_gram21_run0 : Option (Grid 12) := box20987_9_gram21_run0Rows.map Grid.ofRows
private theorem box20987_9_gram21_run0_eq : (box20987_9_gram20_left.bind (run row20987Orientation.signs 32 0x93b898a6967593756574985473548673857384636543637296b194b19871537187b086b084b0b6705470b370327076406340b14093b797b591b5b47594759175b5747354705480b3807360525371b4705470b370b5407540b140714065745074735471547054654353415041b4705470764075406340b430b13060525471507175416570b370764071407130)) = box20987_9_gram21_run0 := by decide +kernel

private def box20987_9_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_9_gram21_run0.bind (run row20987Orientation.signs 32 0x93b898a6967593756574985473548673857384636543637296b194b19871537187b086b084b0b6705470b370327076406340b14093b797b591b5b47594759175b5747354705480b380736052))).map Grid.toRows)
private def box20987_9_gram21_run32 : Option (Grid 12) := box20987_9_gram21_run32Rows.map Grid.ofRows
private theorem box20987_9_gram21_run32_eq : (box20987_9_gram21_run0.bind (run row20987Orientation.signs 32 0x93b898a6967593756574985473548673857384636543637296b194b19871537187b086b084b0b6705470b370327076406340b14093b797b591b5b47594759175b5747354705480b380736052)) = box20987_9_gram21_run32 := by decide +kernel

private def box20987_9_gram21_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_9_gram21_run32.bind (run row20987Orientation.signs 6 0x93b898a69675937565749854))).map Grid.toRows)
private def box20987_9_gram21_run64 : Option (Grid 12) := box20987_9_gram21_run64Rows.map Grid.ofRows
private theorem box20987_9_gram21_run64_eq : (box20987_9_gram21_run32.bind (run row20987Orientation.signs 6 0x93b898a69675937565749854)) = box20987_9_gram21_run64 := by decide +kernel

private theorem box20987_9_gram21_run : box20987_9_gram20_left.bind (run row20987Orientation.signs 70 0x93b898a6967593756574985473548673857384636543637296b194b19871537187b086b084b0b6705470b370327076406340b14093b797b591b5b47594759175b5747354705480b3807360525371b4705470b370b5407540b140714065745074735471547054654353415041b4705470764075406340b430b13060525471507175416570b370764071407130) = box20987_9_gram21_run64 :=
  run_from_eq row20987Orientation.signs 32 38 0x93b898a6967593756574985473548673857384636543637296b194b19871537187b086b084b0b6705470b370327076406340b14093b797b591b5b47594759175b5747354705480b3807360525371b4705470b370b5407540b140714065745074735471547054654353415041b4705470764075406340b430b13060525471507175416570b370764071407130 box20987_9_gram21_run0_eq (run_from_eq row20987Orientation.signs 32 6 0x93b898a6967593756574985473548673857384636543637296b194b19871537187b086b084b0b6705470b370327076406340b14093b797b591b5b47594759175b5747354705480b380736052 box20987_9_gram21_run32_eq (box20987_9_gram21_run64_eq))

def box20987_9_gram21 : Tree 12 := .close 70 0x93b898a6967593756574985473548673857384636543637296b194b19871537187b086b084b0b6705470b370327076406340b14093b797b591b5b47594759175b5747354705480b3807360525371b4705470b370b5407540b140714065745074735471547054654353415041b4705470764075406340b430b13060525471507175416570b370764071407130
private theorem box20987_9_gram21_checked : box20987_9_gram21.checkToFrom row20987Orientation.signs (fun _ => false) box20987_9_gram20_left = true :=
  Tree.checkToFrom_close_eq box20987_9_gram21_run (by decide +kernel)

private theorem box20987_9_gram22_run : box20987_9_gram20_right.bind (run row20987Orientation.signs 0 0x0) = box20987_9_gram20_right :=
  run_from_zero row20987Orientation.signs 0 box20987_9_gram20_right

private def box20987_9_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_9_gram20_right 0 0 0 11 (83672641119559) false).map Grid.toRows)
private def box20987_9_gram22_left : Option (Grid 12) := box20987_9_gram22_leftRows.map Grid.ofRows
private theorem box20987_9_gram22_left_eq : splitChild? row20987Orientation.signs box20987_9_gram20_right 0 0 0 11 (83672641119559) false = box20987_9_gram22_left := by decide +kernel

private def box20987_9_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_9_gram20_right 0 0 0 11 (83672641119559) true).map Grid.toRows)
private def box20987_9_gram22_right : Option (Grid 12) := box20987_9_gram22_rightRows.map Grid.ofRows
private theorem box20987_9_gram22_right_eq : splitChild? row20987Orientation.signs box20987_9_gram20_right 0 0 0 11 (83672641119559) true = box20987_9_gram22_right := by decide +kernel

private def box20987_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_9_gram22_left.bind (run row20987Orientation.signs 14 0x60727640b130703232b0b370b2706072703232b0b370b27076407032))).map Grid.toRows)
private def box20987_9_gram23_run0 : Option (Grid 12) := box20987_9_gram23_run0Rows.map Grid.ofRows
private theorem box20987_9_gram23_run0_eq : (box20987_9_gram22_left.bind (run row20987Orientation.signs 14 0x60727640b130703232b0b370b2706072703232b0b370b27076407032)) = box20987_9_gram23_run0 := by decide +kernel

private theorem box20987_9_gram23_run : box20987_9_gram22_left.bind (run row20987Orientation.signs 14 0x60727640b130703232b0b370b2706072703232b0b370b27076407032) = box20987_9_gram23_run0 :=
  box20987_9_gram23_run0_eq

private def box20987_9_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_9_gram23_run0 0 0 0 7 (116347501879763) false).map Grid.toRows)
private def box20987_9_gram23_left : Option (Grid 12) := box20987_9_gram23_leftRows.map Grid.ofRows
private theorem box20987_9_gram23_left_eq : splitChild? row20987Orientation.signs box20987_9_gram23_run0 0 0 0 7 (116347501879763) false = box20987_9_gram23_left := by decide +kernel

private def box20987_9_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_9_gram23_run0 0 0 0 7 (116347501879763) true).map Grid.toRows)
private def box20987_9_gram23_right : Option (Grid 12) := box20987_9_gram23_rightRows.map Grid.ofRows
private theorem box20987_9_gram23_right_eq : splitChild? row20987Orientation.signs box20987_9_gram23_run0 0 0 0 7 (116347501879763) true = box20987_9_gram23_right := by decide +kernel

private def box20987_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_9_gram23_left.bind (run row20987Orientation.signs 22 0x53b993b8937597b1987187b0b13093b797b591b5917580b3b573b5327532537132b0b370b270734071407130))).map Grid.toRows)
private def box20987_9_gram24_run0 : Option (Grid 12) := box20987_9_gram24_run0Rows.map Grid.ofRows
private theorem box20987_9_gram24_run0_eq : (box20987_9_gram23_left.bind (run row20987Orientation.signs 22 0x53b993b8937597b1987187b0b13093b797b591b5917580b3b573b5327532537132b0b370b270734071407130)) = box20987_9_gram24_run0 := by decide +kernel

private theorem box20987_9_gram24_run : box20987_9_gram23_left.bind (run row20987Orientation.signs 22 0x53b993b8937597b1987187b0b13093b797b591b5917580b3b573b5327532537132b0b370b270734071407130) = box20987_9_gram24_run0 :=
  box20987_9_gram24_run0_eq

def box20987_9_gram24 : Tree 12 := .close 22 0x53b993b8937597b1987187b0b13093b797b591b5917580b3b573b5327532537132b0b370b270734071407130
private theorem box20987_9_gram24_checked : box20987_9_gram24.checkToFrom row20987Orientation.signs (fun _ => false) box20987_9_gram23_left = true :=
  Tree.checkToFrom_close_eq box20987_9_gram24_run (by decide +kernel)

private def box20987_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_9_gram23_right.bind (run row20987Orientation.signs 32 0x93a898b79875a375937597b387b3a78397538753b382853275325371a761825182b032b071406140b320a5b985b953b9a1b993b8b59793759175a16480b3b2732173ba63a4636072b5327532703297b1987185715371935132b0b670b370b2707640634071406140b130b32097b591b5917587b3b57380736072b53275327032537132b0b370b2707640714071307320))).map Grid.toRows)
private def box20987_9_gram25_run0 : Option (Grid 12) := box20987_9_gram25_run0Rows.map Grid.ofRows
private theorem box20987_9_gram25_run0_eq : (box20987_9_gram23_right.bind (run row20987Orientation.signs 32 0x93a898b79875a375937597b387b3a78397538753b382853275325371a761825182b032b071406140b320a5b985b953b9a1b993b8b59793759175a16480b3b2732173ba63a4636072b5327532703297b1987185715371935132b0b670b370b2707640634071406140b130b32097b591b5917587b3b57380736072b53275327032537132b0b370b2707640714071307320)) = box20987_9_gram25_run0 := by decide +kernel

private def box20987_9_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_9_gram25_run0.bind (run row20987Orientation.signs 32 0x93a898b79875a375937597b387b3a78397538753b382853275325371a761825182b032b071406140b320a5b985b953b9a1b993b8b59793759175a16480b3b2732173ba63a4636072b5327532703297b1))).map Grid.toRows)
private def box20987_9_gram25_run32 : Option (Grid 12) := box20987_9_gram25_run32Rows.map Grid.ofRows
private theorem box20987_9_gram25_run32_eq : (box20987_9_gram25_run0.bind (run row20987Orientation.signs 32 0x93a898b79875a375937597b387b3a78397538753b382853275325371a761825182b032b071406140b320a5b985b953b9a1b993b8b59793759175a16480b3b2732173ba63a4636072b5327532703297b1)) = box20987_9_gram25_run32 := by decide +kernel

private def box20987_9_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_9_gram25_run32.bind (run row20987Orientation.signs 8 0x93a898b79875a375937597b387b3a783))).map Grid.toRows)
private def box20987_9_gram25_run64 : Option (Grid 12) := box20987_9_gram25_run64Rows.map Grid.ofRows
private theorem box20987_9_gram25_run64_eq : (box20987_9_gram25_run32.bind (run row20987Orientation.signs 8 0x93a898b79875a375937597b387b3a783)) = box20987_9_gram25_run64 := by decide +kernel

private theorem box20987_9_gram25_run : box20987_9_gram23_right.bind (run row20987Orientation.signs 72 0x93a898b79875a375937597b387b3a78397538753b382853275325371a761825182b032b071406140b320a5b985b953b9a1b993b8b59793759175a16480b3b2732173ba63a4636072b5327532703297b1987185715371935132b0b670b370b2707640634071406140b130b32097b591b5917587b3b57380736072b53275327032537132b0b370b2707640714071307320) = box20987_9_gram25_run64 :=
  run_from_eq row20987Orientation.signs 32 40 0x93a898b79875a375937597b387b3a78397538753b382853275325371a761825182b032b071406140b320a5b985b953b9a1b993b8b59793759175a16480b3b2732173ba63a4636072b5327532703297b1987185715371935132b0b670b370b2707640634071406140b130b32097b591b5917587b3b57380736072b53275327032537132b0b370b2707640714071307320 box20987_9_gram25_run0_eq (run_from_eq row20987Orientation.signs 32 8 0x93a898b79875a375937597b387b3a78397538753b382853275325371a761825182b032b071406140b320a5b985b953b9a1b993b8b59793759175a16480b3b2732173ba63a4636072b5327532703297b1 box20987_9_gram25_run32_eq (box20987_9_gram25_run64_eq))

def box20987_9_gram25 : Tree 12 := .close 72 0x93a898b79875a375937597b387b3a78397538753b382853275325371a761825182b032b071406140b320a5b985b953b9a1b993b8b59793759175a16480b3b2732173ba63a4636072b5327532703297b1987185715371935132b0b670b370b2707640634071406140b130b32097b591b5917587b3b57380736072b53275327032537132b0b370b2707640714071307320
private theorem box20987_9_gram25_checked : box20987_9_gram25.checkToFrom row20987Orientation.signs (fun _ => false) box20987_9_gram23_right = true :=
  Tree.checkToFrom_close_eq box20987_9_gram25_run (by decide +kernel)

def box20987_9_gram23 : Tree 12 := .split 14 0x60727640b130703232b0b370b2706072703232b0b370b27076407032 0 7 (116347501879763) box20987_9_gram24 box20987_9_gram25
private theorem box20987_9_gram23_checked : box20987_9_gram23.checkToFrom row20987Orientation.signs (fun _ => false) box20987_9_gram22_left = true :=
  Tree.checkToFrom_split_eq box20987_9_gram23_run box20987_9_gram23_left_eq box20987_9_gram23_right_eq box20987_9_gram24_checked box20987_9_gram25_checked

private def box20987_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_9_gram22_right.bind (run row20987Orientation.signs 13 0xb130b3206072b27076406072703232b0b370b2707640b4307032))).map Grid.toRows)
private def box20987_9_gram26_run0 : Option (Grid 12) := box20987_9_gram26_run0Rows.map Grid.ofRows
private theorem box20987_9_gram26_run0_eq : (box20987_9_gram22_right.bind (run row20987Orientation.signs 13 0xb130b3206072b27076406072703232b0b370b2707640b4307032)) = box20987_9_gram26_run0 := by decide +kernel

private theorem box20987_9_gram26_run : box20987_9_gram22_right.bind (run row20987Orientation.signs 13 0xb130b3206072b27076406072703232b0b370b2707640b4307032) = box20987_9_gram26_run0 :=
  box20987_9_gram26_run0_eq

private def box20987_9_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_9_gram26_run0 0 0 0 7 (116473938968350) false).map Grid.toRows)
private def box20987_9_gram26_left : Option (Grid 12) := box20987_9_gram26_leftRows.map Grid.ofRows
private theorem box20987_9_gram26_left_eq : splitChild? row20987Orientation.signs box20987_9_gram26_run0 0 0 0 7 (116473938968350) false = box20987_9_gram26_left := by decide +kernel

private def box20987_9_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_9_gram26_run0 0 0 0 7 (116473938968350) true).map Grid.toRows)
private def box20987_9_gram26_right : Option (Grid 12) := box20987_9_gram26_rightRows.map Grid.ofRows
private theorem box20987_9_gram26_right_eq : splitChild? row20987Orientation.signs box20987_9_gram26_run0 0 0 0 7 (116473938968350) true = box20987_9_gram26_right := by decide +kernel

private def box20987_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_9_gram26_left.bind (run row20987Orientation.signs 28 0x85b9b5738573b53275329871537187b0b34097b591b59175736480b3b5738073b5327532537132b0b470b370b27076407340634071407130))).map Grid.toRows)
private def box20987_9_gram27_run0 : Option (Grid 12) := box20987_9_gram27_run0Rows.map Grid.ofRows
private theorem box20987_9_gram27_run0_eq : (box20987_9_gram26_left.bind (run row20987Orientation.signs 28 0x85b9b5738573b53275329871537187b0b34097b591b59175736480b3b5738073b5327532537132b0b470b370b27076407340634071407130)) = box20987_9_gram27_run0 := by decide +kernel

private theorem box20987_9_gram27_run : box20987_9_gram26_left.bind (run row20987Orientation.signs 28 0x85b9b5738573b53275329871537187b0b34097b591b59175736480b3b5738073b5327532537132b0b470b370b27076407340634071407130) = box20987_9_gram27_run0 :=
  box20987_9_gram27_run0_eq

def box20987_9_gram27 : Tree 12 := .close 28 0x85b9b5738573b53275329871537187b0b34097b591b59175736480b3b5738073b5327532537132b0b470b370b27076407340634071407130
private theorem box20987_9_gram27_checked : box20987_9_gram27.checkToFrom row20987Orientation.signs (fun _ => false) box20987_9_gram26_left = true :=
  Tree.checkToFrom_close_eq box20987_9_gram27_run (by decide +kernel)

private def box20987_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_9_gram26_right.bind (run row20987Orientation.signs 32 0x53b993b8937593b4b532753297b194b19871537132b0b470b370b2707140b430b130b32097b591b5917587b3b573b5327532703232b0b370b270714071307320))).map Grid.toRows)
private def box20987_9_gram28_run0 : Option (Grid 12) := box20987_9_gram28_run0Rows.map Grid.ofRows
private theorem box20987_9_gram28_run0_eq : (box20987_9_gram26_right.bind (run row20987Orientation.signs 32 0x53b993b8937593b4b532753297b194b19871537132b0b470b370b2707140b430b130b32097b591b5917587b3b573b5327532703232b0b370b270714071307320)) = box20987_9_gram28_run0 := by decide +kernel

private theorem box20987_9_gram28_run : box20987_9_gram26_right.bind (run row20987Orientation.signs 32 0x53b993b8937593b4b532753297b194b19871537132b0b470b370b2707140b430b130b32097b591b5917587b3b573b5327532703232b0b370b270714071307320) = box20987_9_gram28_run0 :=
  box20987_9_gram28_run0_eq

def box20987_9_gram28 : Tree 12 := .close 32 0x53b993b8937593b4b532753297b194b19871537132b0b470b370b2707140b430b130b32097b591b5917587b3b573b5327532703232b0b370b270714071307320
private theorem box20987_9_gram28_checked : box20987_9_gram28.checkToFrom row20987Orientation.signs (fun _ => false) box20987_9_gram26_right = true :=
  Tree.checkToFrom_close_eq box20987_9_gram28_run (by decide +kernel)

def box20987_9_gram26 : Tree 12 := .split 13 0xb130b3206072b27076406072703232b0b370b2707640b4307032 0 7 (116473938968350) box20987_9_gram27 box20987_9_gram28
private theorem box20987_9_gram26_checked : box20987_9_gram26.checkToFrom row20987Orientation.signs (fun _ => false) box20987_9_gram22_right = true :=
  Tree.checkToFrom_split_eq box20987_9_gram26_run box20987_9_gram26_left_eq box20987_9_gram26_right_eq box20987_9_gram27_checked box20987_9_gram28_checked

def box20987_9_gram22 : Tree 12 := .split 0 0x0 0 11 (83672641119559) box20987_9_gram23 box20987_9_gram26
private theorem box20987_9_gram22_checked : box20987_9_gram22.checkToFrom row20987Orientation.signs (fun _ => false) box20987_9_gram20_right = true :=
  Tree.checkToFrom_split_eq box20987_9_gram22_run box20987_9_gram22_left_eq box20987_9_gram22_right_eq box20987_9_gram23_checked box20987_9_gram26_checked

def box20987_9_gram20 : Tree 12 := .split 0 0x0 0 7 (105003466240864) box20987_9_gram21 box20987_9_gram22
private theorem box20987_9_gram20_checked : box20987_9_gram20.checkToFrom row20987Orientation.signs (fun _ => false) box20987_9_gram19_left = true :=
  Tree.checkToFrom_split_eq box20987_9_gram20_run box20987_9_gram20_left_eq box20987_9_gram20_right_eq box20987_9_gram21_checked box20987_9_gram22_checked

private theorem box20987_9_gram29_run : box20987_9_gram19_right.bind (run row20987Orientation.signs 0 0x0) = box20987_9_gram19_right :=
  run_from_zero row20987Orientation.signs 0 box20987_9_gram19_right

private def box20987_9_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_9_gram19_right 0 0 0 7 (105003466240864) false).map Grid.toRows)
private def box20987_9_gram29_left : Option (Grid 12) := box20987_9_gram29_leftRows.map Grid.ofRows
private theorem box20987_9_gram29_left_eq : splitChild? row20987Orientation.signs box20987_9_gram19_right 0 0 0 7 (105003466240864) false = box20987_9_gram29_left := by decide +kernel

private def box20987_9_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_9_gram19_right 0 0 0 7 (105003466240864) true).map Grid.toRows)
private def box20987_9_gram29_right : Option (Grid 12) := box20987_9_gram29_rightRows.map Grid.ofRows
private theorem box20987_9_gram29_right_eq : splitChild? row20987Orientation.signs box20987_9_gram19_right 0 0 0 7 (105003466240864) true = box20987_9_gram29_right := by decide +kernel

private def box20987_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_9_gram29_left.bind (run row20987Orientation.signs 32 0x84a6a485a5848673857384536372537187b084b0b4707640634085a6a486657473647154705486738073846365436372607260528671537187b084b0b470547032707640634071406574507473547154705480736072605287b1537187b076407540b14071406574507473547154705465436052534150416570b4705470764075406340b430b13054106574507480736052547175416570b3707640734071407130))).map Grid.toRows)
private def box20987_9_gram30_run0 : Option (Grid 12) := box20987_9_gram30_run0Rows.map Grid.ofRows
private theorem box20987_9_gram30_run0_eq : (box20987_9_gram29_left.bind (run row20987Orientation.signs 32 0x84a6a485a5848673857384536372537187b084b0b4707640634085a6a486657473647154705486738073846365436372607260528671537187b084b0b470547032707640634071406574507473547154705480736072605287b1537187b076407540b14071406574507473547154705465436052534150416570b4705470764075406340b430b13054106574507480736052547175416570b3707640734071407130)) = box20987_9_gram30_run0 := by decide +kernel

private def box20987_9_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_9_gram30_run0.bind (run row20987Orientation.signs 32 0x84a6a485a5848673857384536372537187b084b0b4707640634085a6a486657473647154705486738073846365436372607260528671537187b084b0b470547032707640634071406574507473547154705480736072605287b1537187b076407540))).map Grid.toRows)
private def box20987_9_gram30_run32 : Option (Grid 12) := box20987_9_gram30_run32Rows.map Grid.ofRows
private theorem box20987_9_gram30_run32_eq : (box20987_9_gram30_run0.bind (run row20987Orientation.signs 32 0x84a6a485a5848673857384536372537187b084b0b4707640634085a6a486657473647154705486738073846365436372607260528671537187b084b0b470547032707640634071406574507473547154705480736072605287b1537187b076407540)) = box20987_9_gram30_run32 := by decide +kernel

private def box20987_9_gram30_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_9_gram30_run32.bind (run row20987Orientation.signs 17 0x84a6a485a5848673857384536372537187b084b0b4707640634085a6a48665747364))).map Grid.toRows)
private def box20987_9_gram30_run64 : Option (Grid 12) := box20987_9_gram30_run64Rows.map Grid.ofRows
private theorem box20987_9_gram30_run64_eq : (box20987_9_gram30_run32.bind (run row20987Orientation.signs 17 0x84a6a485a5848673857384536372537187b084b0b4707640634085a6a48665747364)) = box20987_9_gram30_run64 := by decide +kernel

private theorem box20987_9_gram30_run : box20987_9_gram29_left.bind (run row20987Orientation.signs 81 0x84a6a485a5848673857384536372537187b084b0b4707640634085a6a486657473647154705486738073846365436372607260528671537187b084b0b470547032707640634071406574507473547154705480736072605287b1537187b076407540b14071406574507473547154705465436052534150416570b4705470764075406340b430b13054106574507480736052547175416570b3707640734071407130) = box20987_9_gram30_run64 :=
  run_from_eq row20987Orientation.signs 32 49 0x84a6a485a5848673857384536372537187b084b0b4707640634085a6a486657473647154705486738073846365436372607260528671537187b084b0b470547032707640634071406574507473547154705480736072605287b1537187b076407540b14071406574507473547154705465436052534150416570b4705470764075406340b430b13054106574507480736052547175416570b3707640734071407130 box20987_9_gram30_run0_eq (run_from_eq row20987Orientation.signs 32 17 0x84a6a485a5848673857384536372537187b084b0b4707640634085a6a486657473647154705486738073846365436372607260528671537187b084b0b470547032707640634071406574507473547154705480736072605287b1537187b076407540 box20987_9_gram30_run32_eq (box20987_9_gram30_run64_eq))

def box20987_9_gram30 : Tree 12 := .close 81 0x84a6a485a5848673857384536372537187b084b0b4707640634085a6a486657473647154705486738073846365436372607260528671537187b084b0b470547032707640634071406574507473547154705480736072605287b1537187b076407540b14071406574507473547154705465436052534150416570b4705470764075406340b430b13054106574507480736052547175416570b3707640734071407130
private theorem box20987_9_gram30_checked : box20987_9_gram30.checkToFrom row20987Orientation.signs (fun _ => false) box20987_9_gram29_left = true :=
  Tree.checkToFrom_close_eq box20987_9_gram30_run (by decide +kernel)

private def box20987_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_9_gram29_right.bind (run row20987Orientation.signs 1 0x7032))).map Grid.toRows)
private def box20987_9_gram31_run0 : Option (Grid 12) := box20987_9_gram31_run0Rows.map Grid.ofRows
private theorem box20987_9_gram31_run0_eq : (box20987_9_gram29_right.bind (run row20987Orientation.signs 1 0x7032)) = box20987_9_gram31_run0 := by decide +kernel

private theorem box20987_9_gram31_run : box20987_9_gram29_right.bind (run row20987Orientation.signs 1 0x7032) = box20987_9_gram31_run0 :=
  box20987_9_gram31_run0_eq

private def box20987_9_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_9_gram31_run0 0 0 0 11 (119046812859068) false).map Grid.toRows)
private def box20987_9_gram31_left : Option (Grid 12) := box20987_9_gram31_leftRows.map Grid.ofRows
private theorem box20987_9_gram31_left_eq : splitChild? row20987Orientation.signs box20987_9_gram31_run0 0 0 0 11 (119046812859068) false = box20987_9_gram31_left := by decide +kernel

private def box20987_9_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_9_gram31_run0 0 0 0 11 (119046812859068) true).map Grid.toRows)
private def box20987_9_gram31_right : Option (Grid 12) := box20987_9_gram31_rightRows.map Grid.ofRows
private theorem box20987_9_gram31_right_eq : splitChild? row20987Orientation.signs box20987_9_gram31_run0 0 0 0 11 (119046812859068) true = box20987_9_gram31_right := by decide +kernel

private def box20987_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_9_gram31_left.bind (run row20987Orientation.signs 32 0x60727032423132b0b370b2707640b430b1302130b3206072703232b0b370b2707640b3206072703232b0b370b270703232b0b370b320b2707640703232b0b370b270))).map Grid.toRows)
private def box20987_9_gram32_run0 : Option (Grid 12) := box20987_9_gram32_run0Rows.map Grid.ofRows
private theorem box20987_9_gram32_run0_eq : (box20987_9_gram31_left.bind (run row20987Orientation.signs 32 0x60727032423132b0b370b2707640b430b1302130b3206072703232b0b370b2707640b3206072703232b0b370b270703232b0b370b320b2707640703232b0b370b270)) = box20987_9_gram32_run0 := by decide +kernel

private def box20987_9_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_9_gram32_run0.bind (run row20987Orientation.signs 1 0x6072))).map Grid.toRows)
private def box20987_9_gram32_run32 : Option (Grid 12) := box20987_9_gram32_run32Rows.map Grid.ofRows
private theorem box20987_9_gram32_run32_eq : (box20987_9_gram32_run0.bind (run row20987Orientation.signs 1 0x6072)) = box20987_9_gram32_run32 := by decide +kernel

private theorem box20987_9_gram32_run : box20987_9_gram31_left.bind (run row20987Orientation.signs 33 0x60727032423132b0b370b2707640b430b1302130b3206072703232b0b370b2707640b3206072703232b0b370b270703232b0b370b320b2707640703232b0b370b270) = box20987_9_gram32_run32 :=
  run_from_eq row20987Orientation.signs 32 1 0x60727032423132b0b370b2707640b430b1302130b3206072703232b0b370b2707640b3206072703232b0b370b270703232b0b370b320b2707640703232b0b370b270 box20987_9_gram32_run0_eq (box20987_9_gram32_run32_eq)

private def box20987_9_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_9_gram32_run32 0 0 0 7 (116717020177873) false).map Grid.toRows)
private def box20987_9_gram32_left : Option (Grid 12) := box20987_9_gram32_leftRows.map Grid.ofRows
private theorem box20987_9_gram32_left_eq : splitChild? row20987Orientation.signs box20987_9_gram32_run32 0 0 0 7 (116717020177873) false = box20987_9_gram32_left := by decide +kernel

private def box20987_9_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_9_gram32_run32 0 0 0 7 (116717020177873) true).map Grid.toRows)
private def box20987_9_gram32_right : Option (Grid 12) := box20987_9_gram32_rightRows.map Grid.ofRows
private theorem box20987_9_gram32_right_eq : splitChild? row20987Orientation.signs box20987_9_gram32_run32 0 0 0 7 (116717020177873) true = box20987_9_gram32_right := by decide +kernel

private def box20987_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_9_gram32_left.bind (run row20987Orientation.signs 32 0x857387b085b9b5738073b53275329871537187b0327097b591b591757364b57381738073b5327532537187b032707640b3406340b140736480b380736072b470b370b27076407340634071407130))).map Grid.toRows)
private def box20987_9_gram33_run0 : Option (Grid 12) := box20987_9_gram33_run0Rows.map Grid.ofRows
private theorem box20987_9_gram33_run0_eq : (box20987_9_gram32_left.bind (run row20987Orientation.signs 32 0x857387b085b9b5738073b53275329871537187b0327097b591b591757364b57381738073b5327532537187b032707640b3406340b140736480b380736072b470b370b27076407340634071407130)) = box20987_9_gram33_run0 := by decide +kernel

private def box20987_9_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_9_gram33_run0.bind (run row20987Orientation.signs 7 0x857387b085b9b5738073b5327532))).map Grid.toRows)
private def box20987_9_gram33_run32 : Option (Grid 12) := box20987_9_gram33_run32Rows.map Grid.ofRows
private theorem box20987_9_gram33_run32_eq : (box20987_9_gram33_run0.bind (run row20987Orientation.signs 7 0x857387b085b9b5738073b5327532)) = box20987_9_gram33_run32 := by decide +kernel

private theorem box20987_9_gram33_run : box20987_9_gram32_left.bind (run row20987Orientation.signs 39 0x857387b085b9b5738073b53275329871537187b0327097b591b591757364b57381738073b5327532537187b032707640b3406340b140736480b380736072b470b370b27076407340634071407130) = box20987_9_gram33_run32 :=
  run_from_eq row20987Orientation.signs 32 7 0x857387b085b9b5738073b53275329871537187b0327097b591b591757364b57381738073b5327532537187b032707640b3406340b140736480b380736072b470b370b27076407340634071407130 box20987_9_gram33_run0_eq (box20987_9_gram33_run32_eq)

def box20987_9_gram33 : Tree 12 := .close 39 0x857387b085b9b5738073b53275329871537187b0327097b591b591757364b57381738073b5327532537187b032707640b3406340b140736480b380736072b470b370b27076407340634071407130
private theorem box20987_9_gram33_checked : box20987_9_gram33.checkToFrom row20987Orientation.signs (fun _ => false) box20987_9_gram32_left = true :=
  Tree.checkToFrom_close_eq box20987_9_gram33_run (by decide +kernel)

private def box20987_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_9_gram32_right.bind (run row20987Orientation.signs 32 0xb8738753b382538287b153718251b2707140b130b320321085b975b9985482b3b573857381732173975387538453b53275328432703294b198715471537187b0b470b370b27042707140b1302130b320321085b993b893b791b59475917582b380b3b57321738463b532753270329871537187b082b032b0b370b2707140b430b1302130b320321097b591b5917580b3b573827321738073b53275327032537132b0b370b270714071307320))).map Grid.toRows)
private def box20987_9_gram34_run0 : Option (Grid 12) := box20987_9_gram34_run0Rows.map Grid.ofRows
private theorem box20987_9_gram34_run0_eq : (box20987_9_gram32_right.bind (run row20987Orientation.signs 32 0xb8738753b382538287b153718251b2707140b130b320321085b975b9985482b3b573857381732173975387538453b53275328432703294b198715471537187b0b470b370b27042707140b1302130b320321085b993b893b791b59475917582b380b3b57321738463b532753270329871537187b082b032b0b370b2707140b430b1302130b320321097b591b5917580b3b573827321738073b53275327032537132b0b370b270714071307320)) = box20987_9_gram34_run0 := by decide +kernel

private def box20987_9_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_9_gram34_run0.bind (run row20987Orientation.signs 32 0xb8738753b382538287b153718251b2707140b130b320321085b975b9985482b3b573857381732173975387538453b53275328432703294b198715471537187b0b470b370b27042707140b1302130b320321085b993b893b791b59475917582b380b3b57321738463b5327532))).map Grid.toRows)
private def box20987_9_gram34_run32 : Option (Grid 12) := box20987_9_gram34_run32Rows.map Grid.ofRows
private theorem box20987_9_gram34_run32_eq : (box20987_9_gram34_run0.bind (run row20987Orientation.signs 32 0xb8738753b382538287b153718251b2707140b130b320321085b975b9985482b3b573857381732173975387538453b53275328432703294b198715471537187b0b470b370b27042707140b1302130b320321085b993b893b791b59475917582b380b3b57321738463b5327532)) = box20987_9_gram34_run32 := by decide +kernel

private def box20987_9_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_9_gram34_run32.bind (run row20987Orientation.signs 22 0xb8738753b382538287b153718251b2707140b130b320321085b975b9985482b3b57385738173217397538753))).map Grid.toRows)
private def box20987_9_gram34_run64 : Option (Grid 12) := box20987_9_gram34_run64Rows.map Grid.ofRows
private theorem box20987_9_gram34_run64_eq : (box20987_9_gram34_run32.bind (run row20987Orientation.signs 22 0xb8738753b382538287b153718251b2707140b130b320321085b975b9985482b3b57385738173217397538753)) = box20987_9_gram34_run64 := by decide +kernel

private theorem box20987_9_gram34_run : box20987_9_gram32_right.bind (run row20987Orientation.signs 86 0xb8738753b382538287b153718251b2707140b130b320321085b975b9985482b3b573857381732173975387538453b53275328432703294b198715471537187b0b470b370b27042707140b1302130b320321085b993b893b791b59475917582b380b3b57321738463b532753270329871537187b082b032b0b370b2707140b430b1302130b320321097b591b5917580b3b573827321738073b53275327032537132b0b370b270714071307320) = box20987_9_gram34_run64 :=
  run_from_eq row20987Orientation.signs 32 54 0xb8738753b382538287b153718251b2707140b130b320321085b975b9985482b3b573857381732173975387538453b53275328432703294b198715471537187b0b470b370b27042707140b1302130b320321085b993b893b791b59475917582b380b3b57321738463b532753270329871537187b082b032b0b370b2707140b430b1302130b320321097b591b5917580b3b573827321738073b53275327032537132b0b370b270714071307320 box20987_9_gram34_run0_eq (run_from_eq row20987Orientation.signs 32 22 0xb8738753b382538287b153718251b2707140b130b320321085b975b9985482b3b573857381732173975387538453b53275328432703294b198715471537187b0b470b370b27042707140b1302130b320321085b993b893b791b59475917582b380b3b57321738463b5327532 box20987_9_gram34_run32_eq (box20987_9_gram34_run64_eq))

def box20987_9_gram34 : Tree 12 := .close 86 0xb8738753b382538287b153718251b2707140b130b320321085b975b9985482b3b573857381732173975387538453b53275328432703294b198715471537187b0b470b370b27042707140b1302130b320321085b993b893b791b59475917582b380b3b57321738463b532753270329871537187b082b032b0b370b2707140b430b1302130b320321097b591b5917580b3b573827321738073b53275327032537132b0b370b270714071307320
private theorem box20987_9_gram34_checked : box20987_9_gram34.checkToFrom row20987Orientation.signs (fun _ => false) box20987_9_gram32_right = true :=
  Tree.checkToFrom_close_eq box20987_9_gram34_run (by decide +kernel)

def box20987_9_gram32 : Tree 12 := .split 33 0x60727032423132b0b370b2707640b430b1302130b3206072703232b0b370b2707640b3206072703232b0b370b270703232b0b370b320b2707640703232b0b370b270 0 7 (116717020177873) box20987_9_gram33 box20987_9_gram34
private theorem box20987_9_gram32_checked : box20987_9_gram32.checkToFrom row20987Orientation.signs (fun _ => false) box20987_9_gram31_left = true :=
  Tree.checkToFrom_split_eq box20987_9_gram32_run box20987_9_gram32_left_eq box20987_9_gram32_right_eq box20987_9_gram33_checked box20987_9_gram34_checked

private def box20987_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_9_gram31_right.bind (run row20987Orientation.signs 19 0xb1302130b320703232b0b370b270b3206072703232b0b2707640b320703287b032b0b370b270))).map Grid.toRows)
private def box20987_9_gram35_run0 : Option (Grid 12) := box20987_9_gram35_run0Rows.map Grid.ofRows
private theorem box20987_9_gram35_run0_eq : (box20987_9_gram31_right.bind (run row20987Orientation.signs 19 0xb1302130b320703232b0b370b270b3206072703232b0b2707640b320703287b032b0b370b270)) = box20987_9_gram35_run0 := by decide +kernel

private theorem box20987_9_gram35_run : box20987_9_gram31_right.bind (run row20987Orientation.signs 19 0xb1302130b320703232b0b370b270b3206072703232b0b2707640b320703287b032b0b370b270) = box20987_9_gram35_run0 :=
  box20987_9_gram35_run0_eq

private def box20987_9_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_9_gram35_run0 0 0 0 7 (116984657705627) false).map Grid.toRows)
private def box20987_9_gram35_left : Option (Grid 12) := box20987_9_gram35_leftRows.map Grid.ofRows
private theorem box20987_9_gram35_left_eq : splitChild? row20987Orientation.signs box20987_9_gram35_run0 0 0 0 7 (116984657705627) false = box20987_9_gram35_left := by decide +kernel

private def box20987_9_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_9_gram35_run0 0 0 0 7 (116984657705627) true).map Grid.toRows)
private def box20987_9_gram35_right : Option (Grid 12) := box20987_9_gram35_rightRows.map Grid.ofRows
private theorem box20987_9_gram35_right_eq : splitChild? row20987Orientation.signs box20987_9_gram35_run0 0 0 0 7 (116984657705627) true = box20987_9_gram35_right := by decide +kernel

private def box20987_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_9_gram35_left.bind (run row20987Orientation.signs 32 0xa285a265a584a284657485738273845375625471537187b084b03270a46085b965a8a584a08465747364a0838673a5738573657380738463a062b53275329871b571547187b084b0327076406340b14085b9b387a486a38697b591b59175a764736481738073a4638463864398b26072b5327532b571537187b084b082b0b47076406340b430b13080b380736072b370b270427032707640734071407130))).map Grid.toRows)
private def box20987_9_gram36_run0 : Option (Grid 12) := box20987_9_gram36_run0Rows.map Grid.ofRows
private theorem box20987_9_gram36_run0_eq : (box20987_9_gram35_left.bind (run row20987Orientation.signs 32 0xa285a265a584a284657485738273845375625471537187b084b03270a46085b965a8a584a08465747364a0838673a5738573657380738463a062b53275329871b571547187b084b0327076406340b14085b9b387a486a38697b591b59175a764736481738073a4638463864398b26072b5327532b571537187b084b082b0b47076406340b430b13080b380736072b370b270427032707640734071407130)) = box20987_9_gram36_run0 := by decide +kernel

private def box20987_9_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_9_gram36_run0.bind (run row20987Orientation.signs 32 0xa285a265a584a284657485738273845375625471537187b084b03270a46085b965a8a584a08465747364a0838673a5738573657380738463a062b53275329871b571547187b084b0327076406340b14085b9b387a486a38697b591b59175))).map Grid.toRows)
private def box20987_9_gram36_run32 : Option (Grid 12) := box20987_9_gram36_run32Rows.map Grid.ofRows
private theorem box20987_9_gram36_run32_eq : (box20987_9_gram36_run0.bind (run row20987Orientation.signs 32 0xa285a265a584a284657485738273845375625471537187b084b03270a46085b965a8a584a08465747364a0838673a5738573657380738463a062b53275329871b571547187b084b0327076406340b14085b9b387a486a38697b591b59175)) = box20987_9_gram36_run32 := by decide +kernel

private def box20987_9_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_9_gram36_run32.bind (run row20987Orientation.signs 15 0xa285a265a584a284657485738273845375625471537187b084b03270a460))).map Grid.toRows)
private def box20987_9_gram36_run64 : Option (Grid 12) := box20987_9_gram36_run64Rows.map Grid.ofRows
private theorem box20987_9_gram36_run64_eq : (box20987_9_gram36_run32.bind (run row20987Orientation.signs 15 0xa285a265a584a284657485738273845375625471537187b084b03270a460)) = box20987_9_gram36_run64 := by decide +kernel

private theorem box20987_9_gram36_run : box20987_9_gram35_left.bind (run row20987Orientation.signs 79 0xa285a265a584a284657485738273845375625471537187b084b03270a46085b965a8a584a08465747364a0838673a5738573657380738463a062b53275329871b571547187b084b0327076406340b14085b9b387a486a38697b591b59175a764736481738073a4638463864398b26072b5327532b571537187b084b082b0b47076406340b430b13080b380736072b370b270427032707640734071407130) = box20987_9_gram36_run64 :=
  run_from_eq row20987Orientation.signs 32 47 0xa285a265a584a284657485738273845375625471537187b084b03270a46085b965a8a584a08465747364a0838673a5738573657380738463a062b53275329871b571547187b084b0327076406340b14085b9b387a486a38697b591b59175a764736481738073a4638463864398b26072b5327532b571537187b084b082b0b47076406340b430b13080b380736072b370b270427032707640734071407130 box20987_9_gram36_run0_eq (run_from_eq row20987Orientation.signs 32 15 0xa285a265a584a284657485738273845375625471537187b084b03270a46085b965a8a584a08465747364a0838673a5738573657380738463a062b53275329871b571547187b084b0327076406340b14085b9b387a486a38697b591b59175 box20987_9_gram36_run32_eq (box20987_9_gram36_run64_eq))

def box20987_9_gram36 : Tree 12 := .close 79 0xa285a265a584a284657485738273845375625471537187b084b03270a46085b965a8a584a08465747364a0838673a5738573657380738463a062b53275329871b571547187b084b0327076406340b14085b9b387a486a38697b591b59175a764736481738073a4638463864398b26072b5327532b571537187b084b082b0b47076406340b430b13080b380736072b370b270427032707640734071407130
private theorem box20987_9_gram36_checked : box20987_9_gram36.checkToFrom row20987Orientation.signs (fun _ => false) box20987_9_gram35_left = true :=
  Tree.checkToFrom_close_eq box20987_9_gram36_run (by decide +kernel)

private def box20987_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_9_gram35_right.bind (run row20987Orientation.signs 32 0xb197b187918797b587b591b5b175b583b5738573817397538753b382753287b153718251b3707140321085b993b881732173b5327532703287b19871b571537187b082b0b370b2707140b1302130b320321093b797b591b591758573817321738073b5327532703287b1b5715371b370b2707140b1302130b320321081732173703287b1b370b2703270714071307320))).map Grid.toRows)
private def box20987_9_gram37_run0 : Option (Grid 12) := box20987_9_gram37_run0Rows.map Grid.ofRows
private theorem box20987_9_gram37_run0_eq : (box20987_9_gram35_right.bind (run row20987Orientation.signs 32 0xb197b187918797b587b591b5b175b583b5738573817397538753b382753287b153718251b3707140321085b993b881732173b5327532703287b19871b571537187b082b0b370b2707140b1302130b320321093b797b591b591758573817321738073b5327532703287b1b5715371b370b2707140b1302130b320321081732173703287b1b370b2703270714071307320)) = box20987_9_gram37_run0 := by decide +kernel

private def box20987_9_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_9_gram37_run0.bind (run row20987Orientation.signs 32 0xb197b187918797b587b591b5b175b583b5738573817397538753b382753287b153718251b3707140321085b993b881732173b5327532703287b19871b571537187b082b0b370b2707140b1302130b320))).map Grid.toRows)
private def box20987_9_gram37_run32 : Option (Grid 12) := box20987_9_gram37_run32Rows.map Grid.ofRows
private theorem box20987_9_gram37_run32_eq : (box20987_9_gram37_run0.bind (run row20987Orientation.signs 32 0xb197b187918797b587b591b5b175b583b5738573817397538753b382753287b153718251b3707140321085b993b881732173b5327532703287b19871b571537187b082b0b370b2707140b1302130b320)) = box20987_9_gram37_run32 := by decide +kernel

private def box20987_9_gram37_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_9_gram37_run32.bind (run row20987Orientation.signs 8 0xb197b187918797b587b591b5b175b583))).map Grid.toRows)
private def box20987_9_gram37_run64 : Option (Grid 12) := box20987_9_gram37_run64Rows.map Grid.ofRows
private theorem box20987_9_gram37_run64_eq : (box20987_9_gram37_run32.bind (run row20987Orientation.signs 8 0xb197b187918797b587b591b5b175b583)) = box20987_9_gram37_run64 := by decide +kernel

private theorem box20987_9_gram37_run : box20987_9_gram35_right.bind (run row20987Orientation.signs 72 0xb197b187918797b587b591b5b175b583b5738573817397538753b382753287b153718251b3707140321085b993b881732173b5327532703287b19871b571537187b082b0b370b2707140b1302130b320321093b797b591b591758573817321738073b5327532703287b1b5715371b370b2707140b1302130b320321081732173703287b1b370b2703270714071307320) = box20987_9_gram37_run64 :=
  run_from_eq row20987Orientation.signs 32 40 0xb197b187918797b587b591b5b175b583b5738573817397538753b382753287b153718251b3707140321085b993b881732173b5327532703287b19871b571537187b082b0b370b2707140b1302130b320321093b797b591b591758573817321738073b5327532703287b1b5715371b370b2707140b1302130b320321081732173703287b1b370b2703270714071307320 box20987_9_gram37_run0_eq (run_from_eq row20987Orientation.signs 32 8 0xb197b187918797b587b591b5b175b583b5738573817397538753b382753287b153718251b3707140321085b993b881732173b5327532703287b19871b571537187b082b0b370b2707140b1302130b320 box20987_9_gram37_run32_eq (box20987_9_gram37_run64_eq))

def box20987_9_gram37 : Tree 12 := .close 72 0xb197b187918797b587b591b5b175b583b5738573817397538753b382753287b153718251b3707140321085b993b881732173b5327532703287b19871b571537187b082b0b370b2707140b1302130b320321093b797b591b591758573817321738073b5327532703287b1b5715371b370b2707140b1302130b320321081732173703287b1b370b2703270714071307320
private theorem box20987_9_gram37_checked : box20987_9_gram37.checkToFrom row20987Orientation.signs (fun _ => false) box20987_9_gram35_right = true :=
  Tree.checkToFrom_close_eq box20987_9_gram37_run (by decide +kernel)

def box20987_9_gram35 : Tree 12 := .split 19 0xb1302130b320703232b0b370b270b3206072703232b0b2707640b320703287b032b0b370b270 0 7 (116984657705627) box20987_9_gram36 box20987_9_gram37
private theorem box20987_9_gram35_checked : box20987_9_gram35.checkToFrom row20987Orientation.signs (fun _ => false) box20987_9_gram31_right = true :=
  Tree.checkToFrom_split_eq box20987_9_gram35_run box20987_9_gram35_left_eq box20987_9_gram35_right_eq box20987_9_gram36_checked box20987_9_gram37_checked

def box20987_9_gram31 : Tree 12 := .split 1 0x7032 0 11 (119046812859068) box20987_9_gram32 box20987_9_gram35
private theorem box20987_9_gram31_checked : box20987_9_gram31.checkToFrom row20987Orientation.signs (fun _ => false) box20987_9_gram29_right = true :=
  Tree.checkToFrom_split_eq box20987_9_gram31_run box20987_9_gram31_left_eq box20987_9_gram31_right_eq box20987_9_gram32_checked box20987_9_gram35_checked

def box20987_9_gram29 : Tree 12 := .split 0 0x0 0 7 (105003466240864) box20987_9_gram30 box20987_9_gram31
private theorem box20987_9_gram29_checked : box20987_9_gram29.checkToFrom row20987Orientation.signs (fun _ => false) box20987_9_gram19_right = true :=
  Tree.checkToFrom_split_eq box20987_9_gram29_run box20987_9_gram29_left_eq box20987_9_gram29_right_eq box20987_9_gram30_checked box20987_9_gram31_checked

def box20987_9_gram19 : Tree 12 := .split 2 0x73647640 0 11 (101359726989314) box20987_9_gram20 box20987_9_gram29
private theorem box20987_9_gram19_checked : box20987_9_gram19.checkToFrom row20987Orientation.signs (fun _ => false) box20987_9_gram17_right = true :=
  Tree.checkToFrom_split_eq box20987_9_gram19_run box20987_9_gram19_left_eq box20987_9_gram19_right_eq box20987_9_gram20_checked box20987_9_gram29_checked

def box20987_9_gram17 : Tree 12 := .split 0 0x0 0 7 (79193942811275) box20987_9_gram18 box20987_9_gram19
theorem box20987_9_gram17_checked : box20987_9_gram17.checkToFrom row20987Orientation.signs (fun _ => false) box20987_9_gram16_left = true :=
  Tree.checkToFrom_split_eq box20987_9_gram17_run box20987_9_gram17_left_eq box20987_9_gram17_right_eq box20987_9_gram18_checked box20987_9_gram19_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
