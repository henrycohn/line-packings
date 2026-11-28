module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box04.Bounds

/-! # Gram checks for row 20987 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box20987_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_4_gram0_left.bind (run row20987Orientation.signs 19 0xb073705454105021213032102153213032102153703221303210215321303210215321303210))).map Grid.toRows)
private def box20987_4_gram1_run0 : Option (Grid 12) := box20987_4_gram1_run0Rows.map Grid.ofRows
private theorem box20987_4_gram1_run0_eq : (box20987_4_gram0_left.bind (run row20987Orientation.signs 19 0xb073705454105021213032102153213032102153703221303210215321303210215321303210)) = box20987_4_gram1_run0 := by decide +kernel

private theorem box20987_4_gram1_run : box20987_4_gram0_left.bind (run row20987Orientation.signs 19 0xb073705454105021213032102153213032102153703221303210215321303210215321303210) = box20987_4_gram1_run0 :=
  box20987_4_gram1_run0_eq

private def box20987_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_4_gram1_run0 0 0 0 11 (-11781895662907) false).map Grid.toRows)
private def box20987_4_gram1_left : Option (Grid 12) := box20987_4_gram1_leftRows.map Grid.ofRows
private theorem box20987_4_gram1_left_eq : splitChild? row20987Orientation.signs box20987_4_gram1_run0 0 0 0 11 (-11781895662907) false = box20987_4_gram1_left := by decide +kernel

private def box20987_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_4_gram1_run0 0 0 0 11 (-11781895662907) true).map Grid.toRows)
private def box20987_4_gram1_right : Option (Grid 12) := box20987_4_gram1_rightRows.map Grid.ofRows
private theorem box20987_4_gram1_right_eq : splitChild? row20987Orientation.signs box20987_4_gram1_run0 0 0 0 11 (-11781895662907) true = box20987_4_gram1_right := by decide +kernel

private def box20987_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_4_gram1_left.bind (run row20987Orientation.signs 3 0x75b9b540b430))).map Grid.toRows)
private def box20987_4_gram2_run0 : Option (Grid 12) := box20987_4_gram2_run0Rows.map Grid.ofRows
private theorem box20987_4_gram2_run0_eq : (box20987_4_gram1_left.bind (run row20987Orientation.signs 3 0x75b9b540b430)) = box20987_4_gram2_run0 := by decide +kernel

private theorem box20987_4_gram2_run : box20987_4_gram1_left.bind (run row20987Orientation.signs 3 0x75b9b540b430) = box20987_4_gram2_run0 :=
  box20987_4_gram2_run0_eq

def box20987_4_gram2 : Tree 12 := .close 3 0x75b9b540b430
private theorem box20987_4_gram2_checked : box20987_4_gram2.checkToFrom row20987Orientation.signs (fun _ => false) box20987_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box20987_4_gram2_run (by decide +kernel)

private theorem box20987_4_gram3_run : box20987_4_gram1_right.bind (run row20987Orientation.signs 0 0x0) = box20987_4_gram1_right :=
  run_from_zero row20987Orientation.signs 0 box20987_4_gram1_right

private def box20987_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_4_gram1_right 0 0 0 7 (82698574514024) false).map Grid.toRows)
private def box20987_4_gram3_left : Option (Grid 12) := box20987_4_gram3_leftRows.map Grid.ofRows
private theorem box20987_4_gram3_left_eq : splitChild? row20987Orientation.signs box20987_4_gram1_right 0 0 0 7 (82698574514024) false = box20987_4_gram3_left := by decide +kernel

private def box20987_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_4_gram1_right 0 0 0 7 (82698574514024) true).map Grid.toRows)
private def box20987_4_gram3_right : Option (Grid 12) := box20987_4_gram3_rightRows.map Grid.ofRows
private theorem box20987_4_gram3_right_eq : splitChild? row20987Orientation.signs box20987_4_gram1_right 0 0 0 7 (82698574514024) true = box20987_4_gram3_right := by decide +kernel

private def box20987_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_4_gram3_left.bind (run row20987Orientation.signs 5 0x75317540734071407130))).map Grid.toRows)
private def box20987_4_gram4_run0 : Option (Grid 12) := box20987_4_gram4_run0Rows.map Grid.ofRows
private theorem box20987_4_gram4_run0_eq : (box20987_4_gram3_left.bind (run row20987Orientation.signs 5 0x75317540734071407130)) = box20987_4_gram4_run0 := by decide +kernel

private theorem box20987_4_gram4_run : box20987_4_gram3_left.bind (run row20987Orientation.signs 5 0x75317540734071407130) = box20987_4_gram4_run0 :=
  box20987_4_gram4_run0_eq

def box20987_4_gram4 : Tree 12 := .close 5 0x75317540734071407130
private theorem box20987_4_gram4_checked : box20987_4_gram4.checkToFrom row20987Orientation.signs (fun _ => false) box20987_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box20987_4_gram4_run (by decide +kernel)

private theorem box20987_4_gram5_run : box20987_4_gram3_right.bind (run row20987Orientation.signs 0 0x0) = box20987_4_gram3_right :=
  run_from_zero row20987Orientation.signs 0 box20987_4_gram3_right

private def box20987_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_4_gram3_right 0 0 0 11 (24453730675200) false).map Grid.toRows)
private def box20987_4_gram5_left : Option (Grid 12) := box20987_4_gram5_leftRows.map Grid.ofRows
private theorem box20987_4_gram5_left_eq : splitChild? row20987Orientation.signs box20987_4_gram3_right 0 0 0 11 (24453730675200) false = box20987_4_gram5_left := by decide +kernel

private def box20987_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_4_gram3_right 0 0 0 11 (24453730675200) true).map Grid.toRows)
private def box20987_4_gram5_right : Option (Grid 12) := box20987_4_gram5_rightRows.map Grid.ofRows
private theorem box20987_4_gram5_right_eq : splitChild? row20987Orientation.signs box20987_4_gram3_right 0 0 0 11 (24453730675200) true = box20987_4_gram5_right := by decide +kernel

private def box20987_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_4_gram5_left.bind (run row20987Orientation.signs 7 0xb140b13075b9b470b370b540b430))).map Grid.toRows)
private def box20987_4_gram6_run0 : Option (Grid 12) := box20987_4_gram6_run0Rows.map Grid.ofRows
private theorem box20987_4_gram6_run0_eq : (box20987_4_gram5_left.bind (run row20987Orientation.signs 7 0xb140b13075b9b470b370b540b430)) = box20987_4_gram6_run0 := by decide +kernel

private theorem box20987_4_gram6_run : box20987_4_gram5_left.bind (run row20987Orientation.signs 7 0xb140b13075b9b470b370b540b430) = box20987_4_gram6_run0 :=
  box20987_4_gram6_run0_eq

private def box20987_4_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_4_gram6_run0 0 0 0 7 (107838212023309) false).map Grid.toRows)
private def box20987_4_gram6_left : Option (Grid 12) := box20987_4_gram6_leftRows.map Grid.ofRows
private theorem box20987_4_gram6_left_eq : splitChild? row20987Orientation.signs box20987_4_gram6_run0 0 0 0 7 (107838212023309) false = box20987_4_gram6_left := by decide +kernel

private def box20987_4_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_4_gram6_run0 0 0 0 7 (107838212023309) true).map Grid.toRows)
private def box20987_4_gram6_right : Option (Grid 12) := box20987_4_gram6_rightRows.map Grid.ofRows
private theorem box20987_4_gram6_right_eq : splitChild? row20987Orientation.signs box20987_4_gram6_run0 0 0 0 7 (107838212023309) true = box20987_4_gram6_right := by decide +kernel

private def box20987_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_4_gram6_left.bind (run row20987Orientation.signs 22 0x54b994b7b4759753934153415470b5407540541093b891b591755074b57394b15471b470b370734071407130))).map Grid.toRows)
private def box20987_4_gram7_run0 : Option (Grid 12) := box20987_4_gram7_run0Rows.map Grid.ofRows
private theorem box20987_4_gram7_run0_eq : (box20987_4_gram6_left.bind (run row20987Orientation.signs 22 0x54b994b7b4759753934153415470b5407540541093b891b591755074b57394b15471b470b370734071407130)) = box20987_4_gram7_run0 := by decide +kernel

private theorem box20987_4_gram7_run : box20987_4_gram6_left.bind (run row20987Orientation.signs 22 0x54b994b7b4759753934153415470b5407540541093b891b591755074b57394b15471b470b370734071407130) = box20987_4_gram7_run0 :=
  box20987_4_gram7_run0_eq

def box20987_4_gram7 : Tree 12 := .close 22 0x54b994b7b4759753934153415470b5407540541093b891b591755074b57394b15471b470b370734071407130
private theorem box20987_4_gram7_checked : box20987_4_gram7.checkToFrom row20987Orientation.signs (fun _ => false) box20987_4_gram6_left = true :=
  Tree.checkToFrom_close_eq box20987_4_gram7_run (by decide +kernel)

private def box20987_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_4_gram6_right.bind (run row20987Orientation.signs 22 0x51b991b797b591b59753b5327532935132b0b370b2707140b130713093b891b570b3b573b273b07373b0b370))).map Grid.toRows)
private def box20987_4_gram8_run0 : Option (Grid 12) := box20987_4_gram8_run0Rows.map Grid.ofRows
private theorem box20987_4_gram8_run0_eq : (box20987_4_gram6_right.bind (run row20987Orientation.signs 22 0x51b991b797b591b59753b5327532935132b0b370b2707140b130713093b891b570b3b573b273b07373b0b370)) = box20987_4_gram8_run0 := by decide +kernel

private theorem box20987_4_gram8_run : box20987_4_gram6_right.bind (run row20987Orientation.signs 22 0x51b991b797b591b59753b5327532935132b0b370b2707140b130713093b891b570b3b573b273b07373b0b370) = box20987_4_gram8_run0 :=
  box20987_4_gram8_run0_eq

def box20987_4_gram8 : Tree 12 := .close 22 0x51b991b797b591b59753b5327532935132b0b370b2707140b130713093b891b570b3b573b273b07373b0b370
private theorem box20987_4_gram8_checked : box20987_4_gram8.checkToFrom row20987Orientation.signs (fun _ => false) box20987_4_gram6_right = true :=
  Tree.checkToFrom_close_eq box20987_4_gram8_run (by decide +kernel)

def box20987_4_gram6 : Tree 12 := .split 7 0xb140b13075b9b470b370b540b430 0 7 (107838212023309) box20987_4_gram7 box20987_4_gram8
private theorem box20987_4_gram6_checked : box20987_4_gram6.checkToFrom row20987Orientation.signs (fun _ => false) box20987_4_gram5_left = true :=
  Tree.checkToFrom_split_eq box20987_4_gram6_run box20987_4_gram6_left_eq box20987_4_gram6_right_eq box20987_4_gram7_checked box20987_4_gram8_checked

private theorem box20987_4_gram9_run : box20987_4_gram5_right.bind (run row20987Orientation.signs 0 0x0) = box20987_4_gram5_right :=
  run_from_zero row20987Orientation.signs 0 box20987_4_gram5_right

private def box20987_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_4_gram5_right 0 0 0 7 (107838212023309) false).map Grid.toRows)
private def box20987_4_gram9_left : Option (Grid 12) := box20987_4_gram9_leftRows.map Grid.ofRows
private theorem box20987_4_gram9_left_eq : splitChild? row20987Orientation.signs box20987_4_gram5_right 0 0 0 7 (107838212023309) false = box20987_4_gram9_left := by decide +kernel

private def box20987_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_4_gram5_right 0 0 0 7 (107838212023309) true).map Grid.toRows)
private def box20987_4_gram9_right : Option (Grid 12) := box20987_4_gram9_rightRows.map Grid.ofRows
private theorem box20987_4_gram9_right_eq : splitChild? row20987Orientation.signs box20987_4_gram5_right 0 0 0 7 (107838212023309) true = box20987_4_gram9_right := by decide +kernel

private def box20987_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_4_gram9_left.bind (run row20987Orientation.signs 28 0x53b993b8937593b494b19871537197b591b5b475b5747354715487b35470b5407540b340b140b130541050747541b470b370734071407130))).map Grid.toRows)
private def box20987_4_gram10_run0 : Option (Grid 12) := box20987_4_gram10_run0Rows.map Grid.ofRows
private theorem box20987_4_gram10_run0_eq : (box20987_4_gram9_left.bind (run row20987Orientation.signs 28 0x53b993b8937593b494b19871537197b591b5b475b5747354715487b35470b5407540b340b140b130541050747541b470b370734071407130)) = box20987_4_gram10_run0 := by decide +kernel

private theorem box20987_4_gram10_run : box20987_4_gram9_left.bind (run row20987Orientation.signs 28 0x53b993b8937593b494b19871537197b591b5b475b5747354715487b35470b5407540b340b140b130541050747541b470b370734071407130) = box20987_4_gram10_run0 :=
  box20987_4_gram10_run0_eq

def box20987_4_gram10 : Tree 12 := .close 28 0x53b993b8937593b494b19871537197b591b5b475b5747354715487b35470b5407540b340b140b130541050747541b470b370734071407130
private theorem box20987_4_gram10_checked : box20987_4_gram10.checkToFrom row20987Orientation.signs (fun _ => false) box20987_4_gram9_left = true :=
  Tree.checkToFrom_close_eq box20987_4_gram10_run (by decide +kernel)

private def box20987_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_4_gram9_right.bind (run row20987Orientation.signs 16 0x7364b573b37076406340213073646072703232b0b370b2707640607270327640))).map Grid.toRows)
private def box20987_4_gram11_run0 : Option (Grid 12) := box20987_4_gram11_run0Rows.map Grid.ofRows
private theorem box20987_4_gram11_run0_eq : (box20987_4_gram9_right.bind (run row20987Orientation.signs 16 0x7364b573b37076406340213073646072703232b0b370b2707640607270327640)) = box20987_4_gram11_run0 := by decide +kernel

private theorem box20987_4_gram11_run : box20987_4_gram9_right.bind (run row20987Orientation.signs 16 0x7364b573b37076406340213073646072703232b0b370b2707640607270327640) = box20987_4_gram11_run0 :=
  box20987_4_gram11_run0_eq

private def box20987_4_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_4_gram11_run0 0 0 0 11 (42571543844254) false).map Grid.toRows)
private def box20987_4_gram11_left : Option (Grid 12) := box20987_4_gram11_leftRows.map Grid.ofRows
private theorem box20987_4_gram11_left_eq : splitChild? row20987Orientation.signs box20987_4_gram11_run0 0 0 0 11 (42571543844254) false = box20987_4_gram11_left := by decide +kernel

private def box20987_4_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_4_gram11_run0 0 0 0 11 (42571543844254) true).map Grid.toRows)
private def box20987_4_gram11_right : Option (Grid 12) := box20987_4_gram11_rightRows.map Grid.ofRows
private theorem box20987_4_gram11_right_eq : splitChild? row20987Orientation.signs box20987_4_gram11_run0 0 0 0 11 (42571543844254) true = box20987_4_gram11_right := by decide +kernel

private def box20987_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_4_gram11_left.bind (run row20987Orientation.signs 10 0x75b997537532935193b891b5b532b370b270b130))).map Grid.toRows)
private def box20987_4_gram12_run0 : Option (Grid 12) := box20987_4_gram12_run0Rows.map Grid.ofRows
private theorem box20987_4_gram12_run0_eq : (box20987_4_gram11_left.bind (run row20987Orientation.signs 10 0x75b997537532935193b891b5b532b370b270b130)) = box20987_4_gram12_run0 := by decide +kernel

private theorem box20987_4_gram12_run : box20987_4_gram11_left.bind (run row20987Orientation.signs 10 0x75b997537532935193b891b5b532b370b270b130) = box20987_4_gram12_run0 :=
  box20987_4_gram12_run0_eq

def box20987_4_gram12 : Tree 12 := .close 10 0x75b997537532935193b891b5b532b370b270b130
private theorem box20987_4_gram12_checked : box20987_4_gram12.checkToFrom row20987Orientation.signs (fun _ => false) box20987_4_gram11_left = true :=
  Tree.checkToFrom_close_eq box20987_4_gram12_run (by decide +kernel)

private def box20987_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_4_gram11_right.bind (run row20987Orientation.signs 32 0x75b9975393b8b3828253853282b085b982738753987185b991b5917587b380b3b573807397538753753297b1987185b993b891b59175736487b3b5739753b532753297b19871934132b0b370b27076407140b13093b891b594759175736487b3b5327532703297b132b0b370b2707640714091b59175b53275327132703232b0b270b130))).map Grid.toRows)
private def box20987_4_gram13_run0 : Option (Grid 12) := box20987_4_gram13_run0Rows.map Grid.ofRows
private theorem box20987_4_gram13_run0_eq : (box20987_4_gram11_right.bind (run row20987Orientation.signs 32 0x75b9975393b8b3828253853282b085b982738753987185b991b5917587b380b3b573807397538753753297b1987185b993b891b59175736487b3b5739753b532753297b19871934132b0b370b27076407140b13093b891b594759175736487b3b5327532703297b132b0b370b2707640714091b59175b53275327132703232b0b270b130)) = box20987_4_gram13_run0 := by decide +kernel

private def box20987_4_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_4_gram13_run0.bind (run row20987Orientation.signs 32 0x75b9975393b8b3828253853282b085b982738753987185b991b5917587b380b3b573807397538753753297b1987185b993b891b59175736487b3b5739753b532753297b1))).map Grid.toRows)
private def box20987_4_gram13_run32 : Option (Grid 12) := box20987_4_gram13_run32Rows.map Grid.ofRows
private theorem box20987_4_gram13_run32_eq : (box20987_4_gram13_run0.bind (run row20987Orientation.signs 32 0x75b9975393b8b3828253853282b085b982738753987185b991b5917587b380b3b573807397538753753297b1987185b993b891b59175736487b3b5739753b532753297b1)) = box20987_4_gram13_run32 := by decide +kernel

private def box20987_4_gram13_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_4_gram13_run32.bind (run row20987Orientation.signs 2 0x75b99753))).map Grid.toRows)
private def box20987_4_gram13_run64 : Option (Grid 12) := box20987_4_gram13_run64Rows.map Grid.ofRows
private theorem box20987_4_gram13_run64_eq : (box20987_4_gram13_run32.bind (run row20987Orientation.signs 2 0x75b99753)) = box20987_4_gram13_run64 := by decide +kernel

private theorem box20987_4_gram13_run : box20987_4_gram11_right.bind (run row20987Orientation.signs 66 0x75b9975393b8b3828253853282b085b982738753987185b991b5917587b380b3b573807397538753753297b1987185b993b891b59175736487b3b5739753b532753297b19871934132b0b370b27076407140b13093b891b594759175736487b3b5327532703297b132b0b370b2707640714091b59175b53275327132703232b0b270b130) = box20987_4_gram13_run64 :=
  run_from_eq row20987Orientation.signs 32 34 0x75b9975393b8b3828253853282b085b982738753987185b991b5917587b380b3b573807397538753753297b1987185b993b891b59175736487b3b5739753b532753297b19871934132b0b370b27076407140b13093b891b594759175736487b3b5327532703297b132b0b370b2707640714091b59175b53275327132703232b0b270b130 box20987_4_gram13_run0_eq (run_from_eq row20987Orientation.signs 32 2 0x75b9975393b8b3828253853282b085b982738753987185b991b5917587b380b3b573807397538753753297b1987185b993b891b59175736487b3b5739753b532753297b1 box20987_4_gram13_run32_eq (box20987_4_gram13_run64_eq))

def box20987_4_gram13 : Tree 12 := .close 66 0x75b9975393b8b3828253853282b085b982738753987185b991b5917587b380b3b573807397538753753297b1987185b993b891b59175736487b3b5739753b532753297b19871934132b0b370b27076407140b13093b891b594759175736487b3b5327532703297b132b0b370b2707640714091b59175b53275327132703232b0b270b130
private theorem box20987_4_gram13_checked : box20987_4_gram13.checkToFrom row20987Orientation.signs (fun _ => false) box20987_4_gram11_right = true :=
  Tree.checkToFrom_close_eq box20987_4_gram13_run (by decide +kernel)

def box20987_4_gram11 : Tree 12 := .split 16 0x7364b573b37076406340213073646072703232b0b370b2707640607270327640 0 11 (42571543844254) box20987_4_gram12 box20987_4_gram13
private theorem box20987_4_gram11_checked : box20987_4_gram11.checkToFrom row20987Orientation.signs (fun _ => false) box20987_4_gram9_right = true :=
  Tree.checkToFrom_split_eq box20987_4_gram11_run box20987_4_gram11_left_eq box20987_4_gram11_right_eq box20987_4_gram12_checked box20987_4_gram13_checked

def box20987_4_gram9 : Tree 12 := .split 0 0x0 0 7 (107838212023309) box20987_4_gram10 box20987_4_gram11
private theorem box20987_4_gram9_checked : box20987_4_gram9.checkToFrom row20987Orientation.signs (fun _ => false) box20987_4_gram5_right = true :=
  Tree.checkToFrom_split_eq box20987_4_gram9_run box20987_4_gram9_left_eq box20987_4_gram9_right_eq box20987_4_gram10_checked box20987_4_gram11_checked

def box20987_4_gram5 : Tree 12 := .split 0 0x0 0 11 (24453730675200) box20987_4_gram6 box20987_4_gram9
private theorem box20987_4_gram5_checked : box20987_4_gram5.checkToFrom row20987Orientation.signs (fun _ => false) box20987_4_gram3_right = true :=
  Tree.checkToFrom_split_eq box20987_4_gram5_run box20987_4_gram5_left_eq box20987_4_gram5_right_eq box20987_4_gram6_checked box20987_4_gram9_checked

def box20987_4_gram3 : Tree 12 := .split 0 0x0 0 7 (82698574514024) box20987_4_gram4 box20987_4_gram5
private theorem box20987_4_gram3_checked : box20987_4_gram3.checkToFrom row20987Orientation.signs (fun _ => false) box20987_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box20987_4_gram3_run box20987_4_gram3_left_eq box20987_4_gram3_right_eq box20987_4_gram4_checked box20987_4_gram5_checked

def box20987_4_gram1 : Tree 12 := .split 19 0xb073705454105021213032102153213032102153703221303210215321303210215321303210 0 11 (-11781895662907) box20987_4_gram2 box20987_4_gram3
theorem box20987_4_gram1_checked : box20987_4_gram1.checkToFrom row20987Orientation.signs (fun _ => false) box20987_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box20987_4_gram1_run box20987_4_gram1_left_eq box20987_4_gram1_right_eq box20987_4_gram2_checked box20987_4_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
