module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20987Box13.Bounds

/-! # Gram checks for row 20987 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box20987_13_gram20_run : box20987_13_gram19_left.bind (run row20987Orientation.signs 0 0x0) = box20987_13_gram19_left :=
  run_from_zero row20987Orientation.signs 0 box20987_13_gram19_left

private def box20987_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_13_gram19_left 0 0 0 7 (104818199841423) false).map Grid.toRows)
private def box20987_13_gram20_left : Option (Grid 12) := box20987_13_gram20_leftRows.map Grid.ofRows
private theorem box20987_13_gram20_left_eq : splitChild? row20987Orientation.signs box20987_13_gram19_left 0 0 0 7 (104818199841423) false = box20987_13_gram20_left := by decide +kernel

private def box20987_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_13_gram19_left 0 0 0 7 (104818199841423) true).map Grid.toRows)
private def box20987_13_gram20_right : Option (Grid 12) := box20987_13_gram20_rightRows.map Grid.ofRows
private theorem box20987_13_gram20_right_eq : splitChild? row20987Orientation.signs box20987_13_gram19_left 0 0 0 7 (104818199841423) true = box20987_13_gram20_right := by decide +kernel

private def box20987_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_13_gram20_left.bind (run row20987Orientation.signs 32 0x736460526340654360525371b475947565747364654353717640b540634070546052b470657450747354715470546543537154707640754063407140b4755074735471547054b573605253415041657054707640754050736543547153717541b370734071407130))).map Grid.toRows)
private def box20987_13_gram21_run0 : Option (Grid 12) := box20987_13_gram21_run0Rows.map Grid.ofRows
private theorem box20987_13_gram21_run0_eq : (box20987_13_gram20_left.bind (run row20987Orientation.signs 32 0x736460526340654360525371b475947565747364654353717640b540634070546052b470657450747354715470546543537154707640754063407140b4755074735471547054b573605253415041657054707640754050736543547153717541b370734071407130)) = box20987_13_gram21_run0 := by decide +kernel

private def box20987_13_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_13_gram21_run0.bind (run row20987Orientation.signs 20 0x736460526340654360525371b475947565747364654353717640b540634070546052b47065745074))).map Grid.toRows)
private def box20987_13_gram21_run32 : Option (Grid 12) := box20987_13_gram21_run32Rows.map Grid.ofRows
private theorem box20987_13_gram21_run32_eq : (box20987_13_gram21_run0.bind (run row20987Orientation.signs 20 0x736460526340654360525371b475947565747364654353717640b540634070546052b47065745074)) = box20987_13_gram21_run32 := by decide +kernel

private theorem box20987_13_gram21_run : box20987_13_gram20_left.bind (run row20987Orientation.signs 52 0x736460526340654360525371b475947565747364654353717640b540634070546052b470657450747354715470546543537154707640754063407140b4755074735471547054b573605253415041657054707640754050736543547153717541b370734071407130) = box20987_13_gram21_run32 :=
  run_from_eq row20987Orientation.signs 32 20 0x736460526340654360525371b475947565747364654353717640b540634070546052b470657450747354715470546543537154707640754063407140b4755074735471547054b573605253415041657054707640754050736543547153717541b370734071407130 box20987_13_gram21_run0_eq (box20987_13_gram21_run32_eq)

private def box20987_13_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_13_gram21_run32 0 0 0 11 (90862210692870) false).map Grid.toRows)
private def box20987_13_gram21_left : Option (Grid 12) := box20987_13_gram21_leftRows.map Grid.ofRows
private theorem box20987_13_gram21_left_eq : splitChild? row20987Orientation.signs box20987_13_gram21_run32 0 0 0 11 (90862210692870) false = box20987_13_gram21_left := by decide +kernel

private def box20987_13_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_13_gram21_run32 0 0 0 11 (90862210692870) true).map Grid.toRows)
private def box20987_13_gram21_right : Option (Grid 12) := box20987_13_gram21_rightRows.map Grid.ofRows
private theorem box20987_13_gram21_right_eq : splitChild? row20987Orientation.signs box20987_13_gram21_run32 0 0 0 11 (90862210692870) true = box20987_13_gram21_right := by decide +kernel

private def box20987_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_13_gram21_left.bind (run row20987Orientation.signs 26 0x53b8b598859798a69875857396b1987187b086b0b640b340b140614097b591b5b475b57480b38073b670b470b540b340b140b130))).map Grid.toRows)
private def box20987_13_gram22_run0 : Option (Grid 12) := box20987_13_gram22_run0Rows.map Grid.ofRows
private theorem box20987_13_gram22_run0_eq : (box20987_13_gram21_left.bind (run row20987Orientation.signs 26 0x53b8b598859798a69875857396b1987187b086b0b640b340b140614097b591b5b475b57480b38073b670b470b540b340b140b130)) = box20987_13_gram22_run0 := by decide +kernel

private theorem box20987_13_gram22_run : box20987_13_gram21_left.bind (run row20987Orientation.signs 26 0x53b8b598859798a69875857396b1987187b086b0b640b340b140614097b591b5b475b57480b38073b670b470b540b340b140b130) = box20987_13_gram22_run0 :=
  box20987_13_gram22_run0_eq

def box20987_13_gram22 : Tree 12 := .close 26 0x53b8b598859798a69875857396b1987187b086b0b640b340b140614097b591b5b475b57480b38073b670b470b540b340b140b130
private theorem box20987_13_gram22_checked : box20987_13_gram22.checkToFrom row20987Orientation.signs (fun _ => false) box20987_13_gram21_left = true :=
  Tree.checkToFrom_close_eq box20987_13_gram22_run (by decide +kernel)

private def box20987_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_13_gram21_right.bind (run row20987Orientation.signs 23 0x85b9987598548573846394b19871537187b084b0b54097b591b5b574736480b38073b470b370b3406340b140b130))).map Grid.toRows)
private def box20987_13_gram23_run0 : Option (Grid 12) := box20987_13_gram23_run0Rows.map Grid.ofRows
private theorem box20987_13_gram23_run0_eq : (box20987_13_gram21_right.bind (run row20987Orientation.signs 23 0x85b9987598548573846394b19871537187b084b0b54097b591b5b574736480b38073b470b370b3406340b140b130)) = box20987_13_gram23_run0 := by decide +kernel

private theorem box20987_13_gram23_run : box20987_13_gram21_right.bind (run row20987Orientation.signs 23 0x85b9987598548573846394b19871537187b084b0b54097b591b5b574736480b38073b470b370b3406340b140b130) = box20987_13_gram23_run0 :=
  box20987_13_gram23_run0_eq

def box20987_13_gram23 : Tree 12 := .close 23 0x85b9987598548573846394b19871537187b084b0b54097b591b5b574736480b38073b470b370b3406340b140b130
private theorem box20987_13_gram23_checked : box20987_13_gram23.checkToFrom row20987Orientation.signs (fun _ => false) box20987_13_gram21_right = true :=
  Tree.checkToFrom_close_eq box20987_13_gram23_run (by decide +kernel)

def box20987_13_gram21 : Tree 12 := .split 52 0x736460526340654360525371b475947565747364654353717640b540634070546052b470657450747354715470546543537154707640754063407140b4755074735471547054b573605253415041657054707640754050736543547153717541b370734071407130 0 11 (90862210692870) box20987_13_gram22 box20987_13_gram23
private theorem box20987_13_gram21_checked : box20987_13_gram21.checkToFrom row20987Orientation.signs (fun _ => false) box20987_13_gram20_left = true :=
  Tree.checkToFrom_split_eq box20987_13_gram21_run box20987_13_gram21_left_eq box20987_13_gram21_right_eq box20987_13_gram22_checked box20987_13_gram23_checked

private def box20987_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_13_gram20_right.bind (run row20987Orientation.signs 2 0x60727640))).map Grid.toRows)
private def box20987_13_gram24_run0 : Option (Grid 12) := box20987_13_gram24_run0Rows.map Grid.ofRows
private theorem box20987_13_gram24_run0_eq : (box20987_13_gram20_right.bind (run row20987Orientation.signs 2 0x60727640)) = box20987_13_gram24_run0 := by decide +kernel

private theorem box20987_13_gram24_run : box20987_13_gram20_right.bind (run row20987Orientation.signs 2 0x60727640) = box20987_13_gram24_run0 :=
  box20987_13_gram24_run0_eq

private def box20987_13_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_13_gram24_run0 0 0 0 11 (90862210692870) false).map Grid.toRows)
private def box20987_13_gram24_left : Option (Grid 12) := box20987_13_gram24_leftRows.map Grid.ofRows
private theorem box20987_13_gram24_left_eq : splitChild? row20987Orientation.signs box20987_13_gram24_run0 0 0 0 11 (90862210692870) false = box20987_13_gram24_left := by decide +kernel

private def box20987_13_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_13_gram24_run0 0 0 0 11 (90862210692870) true).map Grid.toRows)
private def box20987_13_gram24_right : Option (Grid 12) := box20987_13_gram24_rightRows.map Grid.ofRows
private theorem box20987_13_gram24_right_eq : splitChild? row20987Orientation.signs box20987_13_gram24_run0 0 0 0 11 (90862210692870) true = box20987_13_gram24_right := by decide +kernel

private def box20987_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_13_gram24_left.bind (run row20987Orientation.signs 7 0x7032b130213032b0b370b270b430))).map Grid.toRows)
private def box20987_13_gram25_run0 : Option (Grid 12) := box20987_13_gram25_run0Rows.map Grid.ofRows
private theorem box20987_13_gram25_run0_eq : (box20987_13_gram24_left.bind (run row20987Orientation.signs 7 0x7032b130213032b0b370b270b430)) = box20987_13_gram25_run0 := by decide +kernel

private theorem box20987_13_gram25_run : box20987_13_gram24_left.bind (run row20987Orientation.signs 7 0x7032b130213032b0b370b270b430) = box20987_13_gram25_run0 :=
  box20987_13_gram25_run0_eq

private def box20987_13_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_13_gram25_run0 0 0 0 7 (114916246756975) false).map Grid.toRows)
private def box20987_13_gram25_left : Option (Grid 12) := box20987_13_gram25_leftRows.map Grid.ofRows
private theorem box20987_13_gram25_left_eq : splitChild? row20987Orientation.signs box20987_13_gram25_run0 0 0 0 7 (114916246756975) false = box20987_13_gram25_left := by decide +kernel

private def box20987_13_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_13_gram25_run0 0 0 0 7 (114916246756975) true).map Grid.toRows)
private def box20987_13_gram25_right : Option (Grid 12) := box20987_13_gram25_rightRows.map Grid.ofRows
private theorem box20987_13_gram25_right_eq : splitChild? row20987Orientation.signs box20987_13_gram25_run0 0 0 0 7 (114916246756975) true = box20987_13_gram25_right := by decide +kernel

private def box20987_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_13_gram25_left.bind (run row20987Orientation.signs 32 0xb385b3757354b59385737532543185b953b993b8937597b387b398719371b34093b893b797b591b5917587b3b573b5327532537132b0b470b370b270734071407130))).map Grid.toRows)
private def box20987_13_gram26_run0 : Option (Grid 12) := box20987_13_gram26_run0Rows.map Grid.ofRows
private theorem box20987_13_gram26_run0_eq : (box20987_13_gram25_left.bind (run row20987Orientation.signs 32 0xb385b3757354b59385737532543185b953b993b8937597b387b398719371b34093b893b797b591b5917587b3b573b5327532537132b0b470b370b270734071407130)) = box20987_13_gram26_run0 := by decide +kernel

private def box20987_13_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_13_gram26_run0.bind (run row20987Orientation.signs 1 0xb385))).map Grid.toRows)
private def box20987_13_gram26_run32 : Option (Grid 12) := box20987_13_gram26_run32Rows.map Grid.ofRows
private theorem box20987_13_gram26_run32_eq : (box20987_13_gram26_run0.bind (run row20987Orientation.signs 1 0xb385)) = box20987_13_gram26_run32 := by decide +kernel

private theorem box20987_13_gram26_run : box20987_13_gram25_left.bind (run row20987Orientation.signs 33 0xb385b3757354b59385737532543185b953b993b8937597b387b398719371b34093b893b797b591b5917587b3b573b5327532537132b0b470b370b270734071407130) = box20987_13_gram26_run32 :=
  run_from_eq row20987Orientation.signs 32 1 0xb385b3757354b59385737532543185b953b993b8937597b387b398719371b34093b893b797b591b5917587b3b573b5327532537132b0b470b370b270734071407130 box20987_13_gram26_run0_eq (box20987_13_gram26_run32_eq)

def box20987_13_gram26 : Tree 12 := .close 33 0xb385b3757354b59385737532543185b953b993b8937597b387b398719371b34093b893b797b591b5917587b3b573b5327532537132b0b470b370b270734071407130
private theorem box20987_13_gram26_checked : box20987_13_gram26.checkToFrom row20987Orientation.signs (fun _ => false) box20987_13_gram25_left = true :=
  Tree.checkToFrom_close_eq box20987_13_gram26_run (by decide +kernel)

private def box20987_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_13_gram25_right.bind (run row20987Orientation.signs 32 0x63a996a893a8a398a397a7959875937597b387b3a783a5838753a392b382853275325371962182b032b0b2708640714061402130b32085b953b993b880b7b5979375917597b392b380b3a2838753845392538253b382b532753270325471537182b032b0b270714085b953b993b880b7b5979875937597b380b3b27387538253b5327532703293715371825182b032b0b370b32085b993b893b6b5327532703297b196b198718571537132b0b670b370b2706340714097b591b59275917587b3217380736072b53275327132703232b0b370b270764071407320))).map Grid.toRows)
private def box20987_13_gram27_run0 : Option (Grid 12) := box20987_13_gram27_run0Rows.map Grid.ofRows
private theorem box20987_13_gram27_run0_eq : (box20987_13_gram25_right.bind (run row20987Orientation.signs 32 0x63a996a893a8a398a397a7959875937597b387b3a783a5838753a392b382853275325371962182b032b0b2708640714061402130b32085b953b993b880b7b5979375917597b392b380b3a2838753845392538253b382b532753270325471537182b032b0b270714085b953b993b880b7b5979875937597b380b3b27387538253b5327532703293715371825182b032b0b370b32085b993b893b6b5327532703297b196b198718571537132b0b670b370b2706340714097b591b59275917587b3217380736072b53275327132703232b0b370b270764071407320)) = box20987_13_gram27_run0 := by decide +kernel

private def box20987_13_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_13_gram27_run0.bind (run row20987Orientation.signs 32 0x63a996a893a8a398a397a7959875937597b387b3a783a5838753a392b382853275325371962182b032b0b2708640714061402130b32085b953b993b880b7b5979375917597b392b380b3a2838753845392538253b382b532753270325471537182b032b0b270714085b953b993b880b7b5979875937597b380b3b27387538253b5327532703293715371825182b032b0b370b32085b993b893b6))).map Grid.toRows)
private def box20987_13_gram27_run32 : Option (Grid 12) := box20987_13_gram27_run32Rows.map Grid.ofRows
private theorem box20987_13_gram27_run32_eq : (box20987_13_gram27_run0.bind (run row20987Orientation.signs 32 0x63a996a893a8a398a397a7959875937597b387b3a783a5838753a392b382853275325371962182b032b0b2708640714061402130b32085b953b993b880b7b5979375917597b392b380b3a2838753845392538253b382b532753270325471537182b032b0b270714085b953b993b880b7b5979875937597b380b3b27387538253b5327532703293715371825182b032b0b370b32085b993b893b6)) = box20987_13_gram27_run32 := by decide +kernel

private def box20987_13_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_13_gram27_run32.bind (run row20987Orientation.signs 32 0x63a996a893a8a398a397a7959875937597b387b3a783a5838753a392b382853275325371962182b032b0b2708640714061402130b32085b953b993b880b7b5979375917597b392b380b3a2838753845392538253b382b5327532))).map Grid.toRows)
private def box20987_13_gram27_run64 : Option (Grid 12) := box20987_13_gram27_run64Rows.map Grid.ofRows
private theorem box20987_13_gram27_run64_eq : (box20987_13_gram27_run32.bind (run row20987Orientation.signs 32 0x63a996a893a8a398a397a7959875937597b387b3a783a5838753a392b382853275325371962182b032b0b2708640714061402130b32085b953b993b880b7b5979375917597b392b380b3a2838753845392538253b382b5327532)) = box20987_13_gram27_run64 := by decide +kernel

private def box20987_13_gram27_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_13_gram27_run64.bind (run row20987Orientation.signs 13 0x63a996a893a8a398a397a7959875937597b387b3a783a5838753))).map Grid.toRows)
private def box20987_13_gram27_run96 : Option (Grid 12) := box20987_13_gram27_run96Rows.map Grid.ofRows
private theorem box20987_13_gram27_run96_eq : (box20987_13_gram27_run64.bind (run row20987Orientation.signs 13 0x63a996a893a8a398a397a7959875937597b387b3a783a5838753)) = box20987_13_gram27_run96 := by decide +kernel

private theorem box20987_13_gram27_run : box20987_13_gram25_right.bind (run row20987Orientation.signs 109 0x63a996a893a8a398a397a7959875937597b387b3a783a5838753a392b382853275325371962182b032b0b2708640714061402130b32085b953b993b880b7b5979375917597b392b380b3a2838753845392538253b382b532753270325471537182b032b0b270714085b953b993b880b7b5979875937597b380b3b27387538253b5327532703293715371825182b032b0b370b32085b993b893b6b5327532703297b196b198718571537132b0b670b370b2706340714097b591b59275917587b3217380736072b53275327132703232b0b370b270764071407320) = box20987_13_gram27_run96 :=
  run_from_eq row20987Orientation.signs 32 77 0x63a996a893a8a398a397a7959875937597b387b3a783a5838753a392b382853275325371962182b032b0b2708640714061402130b32085b953b993b880b7b5979375917597b392b380b3a2838753845392538253b382b532753270325471537182b032b0b270714085b953b993b880b7b5979875937597b380b3b27387538253b5327532703293715371825182b032b0b370b32085b993b893b6b5327532703297b196b198718571537132b0b670b370b2706340714097b591b59275917587b3217380736072b53275327132703232b0b370b270764071407320 box20987_13_gram27_run0_eq (run_from_eq row20987Orientation.signs 32 45 0x63a996a893a8a398a397a7959875937597b387b3a783a5838753a392b382853275325371962182b032b0b2708640714061402130b32085b953b993b880b7b5979375917597b392b380b3a2838753845392538253b382b532753270325471537182b032b0b270714085b953b993b880b7b5979875937597b380b3b27387538253b5327532703293715371825182b032b0b370b32085b993b893b6 box20987_13_gram27_run32_eq (run_from_eq row20987Orientation.signs 32 13 0x63a996a893a8a398a397a7959875937597b387b3a783a5838753a392b382853275325371962182b032b0b2708640714061402130b32085b953b993b880b7b5979375917597b392b380b3a2838753845392538253b382b5327532 box20987_13_gram27_run64_eq (box20987_13_gram27_run96_eq)))

def box20987_13_gram27 : Tree 12 := .close 109 0x63a996a893a8a398a397a7959875937597b387b3a783a5838753a392b382853275325371962182b032b0b2708640714061402130b32085b953b993b880b7b5979375917597b392b380b3a2838753845392538253b382b532753270325471537182b032b0b270714085b953b993b880b7b5979875937597b380b3b27387538253b5327532703293715371825182b032b0b370b32085b993b893b6b5327532703297b196b198718571537132b0b670b370b2706340714097b591b59275917587b3217380736072b53275327132703232b0b370b270764071407320
private theorem box20987_13_gram27_checked : box20987_13_gram27.checkToFrom row20987Orientation.signs (fun _ => false) box20987_13_gram25_right = true :=
  Tree.checkToFrom_close_eq box20987_13_gram27_run (by decide +kernel)

def box20987_13_gram25 : Tree 12 := .split 7 0x7032b130213032b0b370b270b430 0 7 (114916246756975) box20987_13_gram26 box20987_13_gram27
private theorem box20987_13_gram25_checked : box20987_13_gram25.checkToFrom row20987Orientation.signs (fun _ => false) box20987_13_gram24_left = true :=
  Tree.checkToFrom_split_eq box20987_13_gram25_run box20987_13_gram25_left_eq box20987_13_gram25_right_eq box20987_13_gram26_checked box20987_13_gram27_checked

private def box20987_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_13_gram24_right.bind (run row20987Orientation.signs 15 0xb1302130b320703232b0b370b270b320703232b0b270703232b0b370b270))).map Grid.toRows)
private def box20987_13_gram28_run0 : Option (Grid 12) := box20987_13_gram28_run0Rows.map Grid.ofRows
private theorem box20987_13_gram28_run0_eq : (box20987_13_gram24_right.bind (run row20987Orientation.signs 15 0xb1302130b320703232b0b370b270b320703232b0b270703232b0b370b270)) = box20987_13_gram28_run0 := by decide +kernel

private theorem box20987_13_gram28_run : box20987_13_gram24_right.bind (run row20987Orientation.signs 15 0xb1302130b320703232b0b370b270b320703232b0b270703232b0b370b270) = box20987_13_gram28_run0 :=
  box20987_13_gram28_run0_eq

private def box20987_13_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_13_gram28_run0 0 0 0 7 (115079547729104) false).map Grid.toRows)
private def box20987_13_gram28_left : Option (Grid 12) := box20987_13_gram28_leftRows.map Grid.ofRows
private theorem box20987_13_gram28_left_eq : splitChild? row20987Orientation.signs box20987_13_gram28_run0 0 0 0 7 (115079547729104) false = box20987_13_gram28_left := by decide +kernel

private def box20987_13_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20987Orientation.signs box20987_13_gram28_run0 0 0 0 7 (115079547729104) true).map Grid.toRows)
private def box20987_13_gram28_right : Option (Grid 12) := box20987_13_gram28_rightRows.map Grid.ofRows
private theorem box20987_13_gram28_right_eq : splitChild? row20987Orientation.signs box20987_13_gram28_run0 0 0 0 7 (115079547729104) true = box20987_13_gram28_right := by decide +kernel

private def box20987_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_13_gram28_left.bind (run row20987Orientation.signs 32 0xb197b187918797b587b591b5b175b58381739753875385b993b89854b57385738453753294b198715471537187b084b0b13085b991b59475736480b3b573987153717640b340634093b791b573648173607287b0b47076406340b13097b5917580b3b573b47380736072b5327532537132b0b370b2707640734071407130))).map Grid.toRows)
private def box20987_13_gram29_run0 : Option (Grid 12) := box20987_13_gram29_run0Rows.map Grid.ofRows
private theorem box20987_13_gram29_run0_eq : (box20987_13_gram28_left.bind (run row20987Orientation.signs 32 0xb197b187918797b587b591b5b175b58381739753875385b993b89854b57385738453753294b198715471537187b084b0b13085b991b59475736480b3b573987153717640b340634093b791b573648173607287b0b47076406340b13097b5917580b3b573b47380736072b5327532537132b0b370b2707640734071407130)) = box20987_13_gram29_run0 := by decide +kernel

private def box20987_13_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_13_gram29_run0.bind (run row20987Orientation.signs 31 0xb197b187918797b587b591b5b175b58381739753875385b993b89854b57385738453753294b198715471537187b084b0b13085b991b59475736480b3b573))).map Grid.toRows)
private def box20987_13_gram29_run32 : Option (Grid 12) := box20987_13_gram29_run32Rows.map Grid.ofRows
private theorem box20987_13_gram29_run32_eq : (box20987_13_gram29_run0.bind (run row20987Orientation.signs 31 0xb197b187918797b587b591b5b175b58381739753875385b993b89854b57385738453753294b198715471537187b084b0b13085b991b59475736480b3b573)) = box20987_13_gram29_run32 := by decide +kernel

private theorem box20987_13_gram29_run : box20987_13_gram28_left.bind (run row20987Orientation.signs 63 0xb197b187918797b587b591b5b175b58381739753875385b993b89854b57385738453753294b198715471537187b084b0b13085b991b59475736480b3b573987153717640b340634093b791b573648173607287b0b47076406340b13097b5917580b3b573b47380736072b5327532537132b0b370b2707640734071407130) = box20987_13_gram29_run32 :=
  run_from_eq row20987Orientation.signs 32 31 0xb197b187918797b587b591b5b175b58381739753875385b993b89854b57385738453753294b198715471537187b084b0b13085b991b59475736480b3b573987153717640b340634093b791b573648173607287b0b47076406340b13097b5917580b3b573b47380736072b5327532537132b0b370b2707640734071407130 box20987_13_gram29_run0_eq (box20987_13_gram29_run32_eq)

def box20987_13_gram29 : Tree 12 := .close 63 0xb197b187918797b587b591b5b175b58381739753875385b993b89854b57385738453753294b198715471537187b084b0b13085b991b59475736480b3b573987153717640b340634093b791b573648173607287b0b47076406340b13097b5917580b3b573b47380736072b5327532537132b0b370b2707640734071407130
private theorem box20987_13_gram29_checked : box20987_13_gram29.checkToFrom row20987Orientation.signs (fun _ => false) box20987_13_gram28_left = true :=
  Tree.checkToFrom_close_eq box20987_13_gram29_run (by decide +kernel)

private def box20987_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_13_gram28_right.bind (run row20987Orientation.signs 32 0x32b993b7b395937597b397539253b53275329371537132b07140b32093b893b691b5b573b5327532703297b196b19871537132b0b670b370b270634071406140b130b32097b591b59275917587b3b573b53275327132703232b0b370b27076407320))).map Grid.toRows)
private def box20987_13_gram30_run0 : Option (Grid 12) := box20987_13_gram30_run0Rows.map Grid.ofRows
private theorem box20987_13_gram30_run0_eq : (box20987_13_gram28_right.bind (run row20987Orientation.signs 32 0x32b993b7b395937597b397539253b53275329371537132b07140b32093b893b691b5b573b5327532703297b196b19871537132b0b670b370b270634071406140b130b32097b591b59275917587b3b573b53275327132703232b0b370b27076407320)) = box20987_13_gram30_run0 := by decide +kernel

private def box20987_13_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20987_13_gram30_run0.bind (run row20987Orientation.signs 17 0x32b993b7b395937597b397539253b53275329371537132b07140b32093b893b691b5))).map Grid.toRows)
private def box20987_13_gram30_run32 : Option (Grid 12) := box20987_13_gram30_run32Rows.map Grid.ofRows
private theorem box20987_13_gram30_run32_eq : (box20987_13_gram30_run0.bind (run row20987Orientation.signs 17 0x32b993b7b395937597b397539253b53275329371537132b07140b32093b893b691b5)) = box20987_13_gram30_run32 := by decide +kernel

private theorem box20987_13_gram30_run : box20987_13_gram28_right.bind (run row20987Orientation.signs 49 0x32b993b7b395937597b397539253b53275329371537132b07140b32093b893b691b5b573b5327532703297b196b19871537132b0b670b370b270634071406140b130b32097b591b59275917587b3b573b53275327132703232b0b370b27076407320) = box20987_13_gram30_run32 :=
  run_from_eq row20987Orientation.signs 32 17 0x32b993b7b395937597b397539253b53275329371537132b07140b32093b893b691b5b573b5327532703297b196b19871537132b0b670b370b270634071406140b130b32097b591b59275917587b3b573b53275327132703232b0b370b27076407320 box20987_13_gram30_run0_eq (box20987_13_gram30_run32_eq)

def box20987_13_gram30 : Tree 12 := .close 49 0x32b993b7b395937597b397539253b53275329371537132b07140b32093b893b691b5b573b5327532703297b196b19871537132b0b670b370b270634071406140b130b32097b591b59275917587b3b573b53275327132703232b0b370b27076407320
private theorem box20987_13_gram30_checked : box20987_13_gram30.checkToFrom row20987Orientation.signs (fun _ => false) box20987_13_gram28_right = true :=
  Tree.checkToFrom_close_eq box20987_13_gram30_run (by decide +kernel)

def box20987_13_gram28 : Tree 12 := .split 15 0xb1302130b320703232b0b370b270b320703232b0b270703232b0b370b270 0 7 (115079547729104) box20987_13_gram29 box20987_13_gram30
private theorem box20987_13_gram28_checked : box20987_13_gram28.checkToFrom row20987Orientation.signs (fun _ => false) box20987_13_gram24_right = true :=
  Tree.checkToFrom_split_eq box20987_13_gram28_run box20987_13_gram28_left_eq box20987_13_gram28_right_eq box20987_13_gram29_checked box20987_13_gram30_checked

def box20987_13_gram24 : Tree 12 := .split 2 0x60727640 0 11 (90862210692870) box20987_13_gram25 box20987_13_gram28
private theorem box20987_13_gram24_checked : box20987_13_gram24.checkToFrom row20987Orientation.signs (fun _ => false) box20987_13_gram20_right = true :=
  Tree.checkToFrom_split_eq box20987_13_gram24_run box20987_13_gram24_left_eq box20987_13_gram24_right_eq box20987_13_gram25_checked box20987_13_gram28_checked

def box20987_13_gram20 : Tree 12 := .split 0 0x0 0 7 (104818199841423) box20987_13_gram21 box20987_13_gram24
theorem box20987_13_gram20_checked : box20987_13_gram20.checkToFrom row20987Orientation.signs (fun _ => false) box20987_13_gram19_left = true :=
  Tree.checkToFrom_split_eq box20987_13_gram20_run box20987_13_gram20_left_eq box20987_13_gram20_right_eq box20987_13_gram21_checked box20987_13_gram24_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
