module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box06.Bounds

/-! # Gram checks for row 5674 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box5674_6_gram17_run : box5674_6_gram3_right.bind (run row5674Orientation.signs 0 0x0) = box5674_6_gram3_right :=
  run_from_zero row5674Orientation.signs 0 box5674_6_gram3_right

private def box5674_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram3_right 0 0 1 9 (63219753662580) false).map Grid.toRows)
private def box5674_6_gram17_left : Option (Grid 12) := box5674_6_gram17_leftRows.map Grid.ofRows
private theorem box5674_6_gram17_left_eq : splitChild? row5674Orientation.signs box5674_6_gram3_right 0 0 1 9 (63219753662580) false = box5674_6_gram17_left := by decide +kernel

private def box5674_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram3_right 0 0 1 9 (63219753662580) true).map Grid.toRows)
private def box5674_6_gram17_right : Option (Grid 12) := box5674_6_gram17_rightRows.map Grid.ofRows
private theorem box5674_6_gram17_right_eq : splitChild? row5674Orientation.signs box5674_6_gram3_right 0 0 1 9 (63219753662580) true = box5674_6_gram17_right := by decide +kernel

private theorem box5674_6_gram18_run : box5674_6_gram17_left.bind (run row5674Orientation.signs 0 0x0) = box5674_6_gram17_left :=
  run_from_zero row5674Orientation.signs 0 box5674_6_gram17_left

private def box5674_6_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram17_left 0 0 3 9 (-167058242280947) false).map Grid.toRows)
private def box5674_6_gram18_left : Option (Grid 12) := box5674_6_gram18_leftRows.map Grid.ofRows
private theorem box5674_6_gram18_left_eq : splitChild? row5674Orientation.signs box5674_6_gram17_left 0 0 3 9 (-167058242280947) false = box5674_6_gram18_left := by decide +kernel

private def box5674_6_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram17_left 0 0 3 9 (-167058242280947) true).map Grid.toRows)
private def box5674_6_gram18_right : Option (Grid 12) := box5674_6_gram18_rightRows.map Grid.ofRows
private theorem box5674_6_gram18_right_eq : splitChild? row5674Orientation.signs box5674_6_gram17_left 0 0 3 9 (-167058242280947) true = box5674_6_gram18_right := by decide +kernel

private def box5674_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram18_left.bind (run row5674Orientation.signs 7 0xa063a697a3978276769372939063))).map Grid.toRows)
private def box5674_6_gram19_run0 : Option (Grid 12) := box5674_6_gram19_run0Rows.map Grid.ofRows
private theorem box5674_6_gram19_run0_eq : (box5674_6_gram18_left.bind (run row5674Orientation.signs 7 0xa063a697a3978276769372939063)) = box5674_6_gram19_run0 := by decide +kernel

private theorem box5674_6_gram19_run : box5674_6_gram18_left.bind (run row5674Orientation.signs 7 0xa063a697a3978276769372939063) = box5674_6_gram19_run0 :=
  box5674_6_gram19_run0_eq

private def box5674_6_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram19_run0 0 0 7 9 (-136507749586644) false).map Grid.toRows)
private def box5674_6_gram19_left : Option (Grid 12) := box5674_6_gram19_leftRows.map Grid.ofRows
private theorem box5674_6_gram19_left_eq : splitChild? row5674Orientation.signs box5674_6_gram19_run0 0 0 7 9 (-136507749586644) false = box5674_6_gram19_left := by decide +kernel

private def box5674_6_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram19_run0 0 0 7 9 (-136507749586644) true).map Grid.toRows)
private def box5674_6_gram19_right : Option (Grid 12) := box5674_6_gram19_rightRows.map Grid.ofRows
private theorem box5674_6_gram19_right_eq : splitChild? row5674Orientation.signs box5674_6_gram19_run0 0 0 7 9 (-136507749586644) true = box5674_6_gram19_right := by decide +kernel

private def box5674_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram19_left.bind (run row5674Orientation.signs 8 0x429040314391926181949173716398a7a697a397))).map Grid.toRows)
private def box5674_6_gram20_run0 : Option (Grid 12) := box5674_6_gram20_run0Rows.map Grid.ofRows
private theorem box5674_6_gram20_run0_eq : (box5674_6_gram19_left.bind (run row5674Orientation.signs 8 0x429040314391926181949173716398a7a697a397)) = box5674_6_gram20_run0 := by decide +kernel

private def box5674_6_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram20_run0.bind (run row5674Orientation.signs 2 0x42904031))).map Grid.toRows)
private def box5674_6_gram20_run8 : Option (Grid 12) := box5674_6_gram20_run8Rows.map Grid.ofRows
private theorem box5674_6_gram20_run8_eq : (box5674_6_gram20_run0.bind (run row5674Orientation.signs 2 0x42904031)) = box5674_6_gram20_run8 := by decide +kernel

private theorem box5674_6_gram20_run : box5674_6_gram19_left.bind (run row5674Orientation.signs 10 0x429040314391926181949173716398a7a697a397) = box5674_6_gram20_run8 :=
  run_from_eq row5674Orientation.signs 8 2 0x429040314391926181949173716398a7a697a397 box5674_6_gram20_run0_eq (box5674_6_gram20_run8_eq)

private def box5674_6_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram20_run8 0 0 3 9 (-186716088383995) false).map Grid.toRows)
private def box5674_6_gram20_left : Option (Grid 12) := box5674_6_gram20_leftRows.map Grid.ofRows
private theorem box5674_6_gram20_left_eq : splitChild? row5674Orientation.signs box5674_6_gram20_run8 0 0 3 9 (-186716088383995) false = box5674_6_gram20_left := by decide +kernel

private def box5674_6_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram20_run8 0 0 3 9 (-186716088383995) true).map Grid.toRows)
private def box5674_6_gram20_right : Option (Grid 12) := box5674_6_gram20_rightRows.map Grid.ofRows
private theorem box5674_6_gram20_right_eq : splitChild? row5674Orientation.signs box5674_6_gram20_run8 0 0 3 9 (-186716088383995) true = box5674_6_gram20_right := by decide +kernel

private def box5674_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram20_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_6_gram21_run0 : Option (Grid 12) := box5674_6_gram21_run0Rows.map Grid.ofRows
private theorem box5674_6_gram21_run0_eq : (box5674_6_gram20_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_6_gram21_run0 := by decide +kernel

private theorem box5674_6_gram21_run : box5674_6_gram20_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_6_gram21_run0 :=
  box5674_6_gram21_run0_eq

def box5674_6_gram21 : Tree 12 := .close 1 0x9031
private theorem box5674_6_gram21_checked : box5674_6_gram21.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram20_left = true :=
  Tree.checkToFrom_close_eq box5674_6_gram21_run (by decide +kernel)

private def box5674_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram20_right.bind (run row5674Orientation.signs 8 0xb184b162b432b291b961b92142702130321074a943a972a942a932a9b396a295b184a49395a2a4928192b162b932b4324391b291a29182914291926132612190987042303210a176a295b184a19391737163804395a2b432a291429192613261804121904230a697a397a1767693a193409390639043b932))).map Grid.toRows)
private def box5674_6_gram22_run0 : Option (Grid 12) := box5674_6_gram22_run0Rows.map Grid.ofRows
private theorem box5674_6_gram22_run0_eq : (box5674_6_gram20_right.bind (run row5674Orientation.signs 8 0xb184b162b432b291b961b92142702130321074a943a972a942a932a9b396a295b184a49395a2a4928192b162b932b4324391b291a29182914291926132612190987042303210a176a295b184a19391737163804395a2b432a291429192613261804121904230a697a397a1767693a193409390639043b932)) = box5674_6_gram22_run0 := by decide +kernel

private def box5674_6_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram22_run0.bind (run row5674Orientation.signs 8 0xb184b162b432b291b961b92142702130321074a943a972a942a932a9b396a295b184a49395a2a4928192b162b932b4324391b291a29182914291926132612190987042303210a176a295b184a19391737163804395a2b432a291429192613261804121904230a697))).map Grid.toRows)
private def box5674_6_gram22_run8 : Option (Grid 12) := box5674_6_gram22_run8Rows.map Grid.ofRows
private theorem box5674_6_gram22_run8_eq : (box5674_6_gram22_run0.bind (run row5674Orientation.signs 8 0xb184b162b432b291b961b92142702130321074a943a972a942a932a9b396a295b184a49395a2a4928192b162b932b4324391b291a29182914291926132612190987042303210a176a295b184a19391737163804395a2b432a291429192613261804121904230a697)) = box5674_6_gram22_run8 := by decide +kernel

private def box5674_6_gram22_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram22_run8.bind (run row5674Orientation.signs 8 0xb184b162b432b291b961b92142702130321074a943a972a942a932a9b396a295b184a49395a2a4928192b162b932b4324391b291a29182914291926132612190987042303210a176a295b184a19391737163804395a2b432))).map Grid.toRows)
private def box5674_6_gram22_run16 : Option (Grid 12) := box5674_6_gram22_run16Rows.map Grid.ofRows
private theorem box5674_6_gram22_run16_eq : (box5674_6_gram22_run8.bind (run row5674Orientation.signs 8 0xb184b162b432b291b961b92142702130321074a943a972a942a932a9b396a295b184a49395a2a4928192b162b932b4324391b291a29182914291926132612190987042303210a176a295b184a19391737163804395a2b432)) = box5674_6_gram22_run16 := by decide +kernel

private def box5674_6_gram22_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram22_run16.bind (run row5674Orientation.signs 8 0xb184b162b432b291b961b92142702130321074a943a972a942a932a9b396a295b184a49395a2a4928192b162b932b4324391b291a29182914291926132612190987042303210a176))).map Grid.toRows)
private def box5674_6_gram22_run24 : Option (Grid 12) := box5674_6_gram22_run24Rows.map Grid.ofRows
private theorem box5674_6_gram22_run24_eq : (box5674_6_gram22_run16.bind (run row5674Orientation.signs 8 0xb184b162b432b291b961b92142702130321074a943a972a942a932a9b396a295b184a49395a2a4928192b162b932b4324391b291a29182914291926132612190987042303210a176)) = box5674_6_gram22_run24 := by decide +kernel

private def box5674_6_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram22_run24.bind (run row5674Orientation.signs 8 0xb184b162b432b291b961b92142702130321074a943a972a942a932a9b396a295b184a49395a2a4928192b162b932b4324391b291a2918291))).map Grid.toRows)
private def box5674_6_gram22_run32 : Option (Grid 12) := box5674_6_gram22_run32Rows.map Grid.ofRows
private theorem box5674_6_gram22_run32_eq : (box5674_6_gram22_run24.bind (run row5674Orientation.signs 8 0xb184b162b432b291b961b92142702130321074a943a972a942a932a9b396a295b184a49395a2a4928192b162b932b4324391b291a2918291)) = box5674_6_gram22_run32 := by decide +kernel

private def box5674_6_gram22_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram22_run32.bind (run row5674Orientation.signs 8 0xb184b162b432b291b961b92142702130321074a943a972a942a932a9b396a295b184a49395a2a492))).map Grid.toRows)
private def box5674_6_gram22_run40 : Option (Grid 12) := box5674_6_gram22_run40Rows.map Grid.ofRows
private theorem box5674_6_gram22_run40_eq : (box5674_6_gram22_run32.bind (run row5674Orientation.signs 8 0xb184b162b432b291b961b92142702130321074a943a972a942a932a9b396a295b184a49395a2a492)) = box5674_6_gram22_run40 := by decide +kernel

private def box5674_6_gram22_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram22_run40.bind (run row5674Orientation.signs 8 0xb184b162b432b291b961b92142702130321074a943a972a9))).map Grid.toRows)
private def box5674_6_gram22_run48 : Option (Grid 12) := box5674_6_gram22_run48Rows.map Grid.ofRows
private theorem box5674_6_gram22_run48_eq : (box5674_6_gram22_run40.bind (run row5674Orientation.signs 8 0xb184b162b432b291b961b92142702130321074a943a972a9)) = box5674_6_gram22_run48 := by decide +kernel

private def box5674_6_gram22_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram22_run48.bind (run row5674Orientation.signs 4 0xb184b162b432b291))).map Grid.toRows)
private def box5674_6_gram22_run56 : Option (Grid 12) := box5674_6_gram22_run56Rows.map Grid.ofRows
private theorem box5674_6_gram22_run56_eq : (box5674_6_gram22_run48.bind (run row5674Orientation.signs 4 0xb184b162b432b291)) = box5674_6_gram22_run56 := by decide +kernel

private theorem box5674_6_gram22_run : box5674_6_gram20_right.bind (run row5674Orientation.signs 60 0xb184b162b432b291b961b92142702130321074a943a972a942a932a9b396a295b184a49395a2a4928192b162b932b4324391b291a29182914291926132612190987042303210a176a295b184a19391737163804395a2b432a291429192613261804121904230a697a397a1767693a193409390639043b932) = box5674_6_gram22_run56 :=
  run_from_eq row5674Orientation.signs 8 52 0xb184b162b432b291b961b92142702130321074a943a972a942a932a9b396a295b184a49395a2a4928192b162b932b4324391b291a29182914291926132612190987042303210a176a295b184a19391737163804395a2b432a291429192613261804121904230a697a397a1767693a193409390639043b932 box5674_6_gram22_run0_eq (run_from_eq row5674Orientation.signs 8 44 0xb184b162b432b291b961b92142702130321074a943a972a942a932a9b396a295b184a49395a2a4928192b162b932b4324391b291a29182914291926132612190987042303210a176a295b184a19391737163804395a2b432a291429192613261804121904230a697 box5674_6_gram22_run8_eq (run_from_eq row5674Orientation.signs 8 36 0xb184b162b432b291b961b92142702130321074a943a972a942a932a9b396a295b184a49395a2a4928192b162b932b4324391b291a29182914291926132612190987042303210a176a295b184a19391737163804395a2b432 box5674_6_gram22_run16_eq (run_from_eq row5674Orientation.signs 8 28 0xb184b162b432b291b961b92142702130321074a943a972a942a932a9b396a295b184a49395a2a4928192b162b932b4324391b291a29182914291926132612190987042303210a176 box5674_6_gram22_run24_eq (run_from_eq row5674Orientation.signs 8 20 0xb184b162b432b291b961b92142702130321074a943a972a942a932a9b396a295b184a49395a2a4928192b162b932b4324391b291a2918291 box5674_6_gram22_run32_eq (run_from_eq row5674Orientation.signs 8 12 0xb184b162b432b291b961b92142702130321074a943a972a942a932a9b396a295b184a49395a2a492 box5674_6_gram22_run40_eq (run_from_eq row5674Orientation.signs 8 4 0xb184b162b432b291b961b92142702130321074a943a972a9 box5674_6_gram22_run48_eq (box5674_6_gram22_run56_eq)))))))

def box5674_6_gram22 : Tree 12 := .close 60 0xb184b162b432b291b961b92142702130321074a943a972a942a932a9b396a295b184a49395a2a4928192b162b932b4324391b291a29182914291926132612190987042303210a176a295b184a19391737163804395a2b432a291429192613261804121904230a697a397a1767693a193409390639043b932
private theorem box5674_6_gram22_checked : box5674_6_gram22.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram20_right = true :=
  Tree.checkToFrom_close_eq box5674_6_gram22_run (by decide +kernel)

def box5674_6_gram20 : Tree 12 := .split 10 0x429040314391926181949173716398a7a697a397 3 9 (-186716088383995) box5674_6_gram21 box5674_6_gram22
private theorem box5674_6_gram20_checked : box5674_6_gram20.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram19_left = true :=
  Tree.checkToFrom_split_eq box5674_6_gram20_run box5674_6_gram20_left_eq box5674_6_gram20_right_eq box5674_6_gram21_checked box5674_6_gram22_checked

private def box5674_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram19_right.bind (run row5674Orientation.signs 8 0xa29595a2403143919261a120a697a297a09771967693917390737290))).map Grid.toRows)
private def box5674_6_gram23_run0 : Option (Grid 12) := box5674_6_gram23_run0Rows.map Grid.ofRows
private theorem box5674_6_gram23_run0_eq : (box5674_6_gram19_right.bind (run row5674Orientation.signs 8 0xa29595a2403143919261a120a697a297a09771967693917390737290)) = box5674_6_gram23_run0 := by decide +kernel

private def box5674_6_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram23_run0.bind (run row5674Orientation.signs 6 0xa29595a2403143919261a120))).map Grid.toRows)
private def box5674_6_gram23_run8 : Option (Grid 12) := box5674_6_gram23_run8Rows.map Grid.ofRows
private theorem box5674_6_gram23_run8_eq : (box5674_6_gram23_run0.bind (run row5674Orientation.signs 6 0xa29595a2403143919261a120)) = box5674_6_gram23_run8 := by decide +kernel

private theorem box5674_6_gram23_run : box5674_6_gram19_right.bind (run row5674Orientation.signs 14 0xa29595a2403143919261a120a697a297a09771967693917390737290) = box5674_6_gram23_run8 :=
  run_from_eq row5674Orientation.signs 8 6 0xa29595a2403143919261a120a697a297a09771967693917390737290 box5674_6_gram23_run0_eq (box5674_6_gram23_run8_eq)

private def box5674_6_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram23_run8 0 0 3 9 (-186716088383995) false).map Grid.toRows)
private def box5674_6_gram23_left : Option (Grid 12) := box5674_6_gram23_leftRows.map Grid.ofRows
private theorem box5674_6_gram23_left_eq : splitChild? row5674Orientation.signs box5674_6_gram23_run8 0 0 3 9 (-186716088383995) false = box5674_6_gram23_left := by decide +kernel

private def box5674_6_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram23_run8 0 0 3 9 (-186716088383995) true).map Grid.toRows)
private def box5674_6_gram23_right : Option (Grid 12) := box5674_6_gram23_rightRows.map Grid.ofRows
private theorem box5674_6_gram23_right_eq : splitChild? row5674Orientation.signs box5674_6_gram23_run8 0 0 3 9 (-186716088383995) true = box5674_6_gram23_right := by decide +kernel

private def box5674_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram23_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_6_gram24_run0 : Option (Grid 12) := box5674_6_gram24_run0Rows.map Grid.ofRows
private theorem box5674_6_gram24_run0_eq : (box5674_6_gram23_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_6_gram24_run0 := by decide +kernel

private theorem box5674_6_gram24_run : box5674_6_gram23_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_6_gram24_run0 :=
  box5674_6_gram24_run0_eq

def box5674_6_gram24 : Tree 12 := .close 1 0x9031
private theorem box5674_6_gram24_checked : box5674_6_gram24.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram23_left = true :=
  Tree.checkToFrom_close_eq box5674_6_gram24_run (by decide +kernel)

private def box5674_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram23_right.bind (run row5674Orientation.signs 8 0x72a5a29595a2a291759072902190a176a2957163904395a250a2a0924391a291926190314031219043a9a697a397a097a176a295769391739063904395a2))).map Grid.toRows)
private def box5674_6_gram25_run0 : Option (Grid 12) := box5674_6_gram25_run0Rows.map Grid.ofRows
private theorem box5674_6_gram25_run0_eq : (box5674_6_gram23_right.bind (run row5674Orientation.signs 8 0x72a5a29595a2a291759072902190a176a2957163904395a250a2a0924391a291926190314031219043a9a697a397a097a176a295769391739063904395a2)) = box5674_6_gram25_run0 := by decide +kernel

private def box5674_6_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram25_run0.bind (run row5674Orientation.signs 8 0x72a5a29595a2a291759072902190a176a2957163904395a250a2a0924391a291926190314031219043a9a697a397))).map Grid.toRows)
private def box5674_6_gram25_run8 : Option (Grid 12) := box5674_6_gram25_run8Rows.map Grid.ofRows
private theorem box5674_6_gram25_run8_eq : (box5674_6_gram25_run0.bind (run row5674Orientation.signs 8 0x72a5a29595a2a291759072902190a176a2957163904395a250a2a0924391a291926190314031219043a9a697a397)) = box5674_6_gram25_run8 := by decide +kernel

private def box5674_6_gram25_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram25_run8.bind (run row5674Orientation.signs 8 0x72a5a29595a2a291759072902190a176a2957163904395a250a2a0924391))).map Grid.toRows)
private def box5674_6_gram25_run16 : Option (Grid 12) := box5674_6_gram25_run16Rows.map Grid.ofRows
private theorem box5674_6_gram25_run16_eq : (box5674_6_gram25_run8.bind (run row5674Orientation.signs 8 0x72a5a29595a2a291759072902190a176a2957163904395a250a2a0924391)) = box5674_6_gram25_run16 := by decide +kernel

private def box5674_6_gram25_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram25_run16.bind (run row5674Orientation.signs 7 0x72a5a29595a2a291759072902190))).map Grid.toRows)
private def box5674_6_gram25_run24 : Option (Grid 12) := box5674_6_gram25_run24Rows.map Grid.ofRows
private theorem box5674_6_gram25_run24_eq : (box5674_6_gram25_run16.bind (run row5674Orientation.signs 7 0x72a5a29595a2a291759072902190)) = box5674_6_gram25_run24 := by decide +kernel

private theorem box5674_6_gram25_run : box5674_6_gram23_right.bind (run row5674Orientation.signs 31 0x72a5a29595a2a291759072902190a176a2957163904395a250a2a0924391a291926190314031219043a9a697a397a097a176a295769391739063904395a2) = box5674_6_gram25_run24 :=
  run_from_eq row5674Orientation.signs 8 23 0x72a5a29595a2a291759072902190a176a2957163904395a250a2a0924391a291926190314031219043a9a697a397a097a176a295769391739063904395a2 box5674_6_gram25_run0_eq (run_from_eq row5674Orientation.signs 8 15 0x72a5a29595a2a291759072902190a176a2957163904395a250a2a0924391a291926190314031219043a9a697a397 box5674_6_gram25_run8_eq (run_from_eq row5674Orientation.signs 8 7 0x72a5a29595a2a291759072902190a176a2957163904395a250a2a0924391 box5674_6_gram25_run16_eq (box5674_6_gram25_run24_eq)))

def box5674_6_gram25 : Tree 12 := .close 31 0x72a5a29595a2a291759072902190a176a2957163904395a250a2a0924391a291926190314031219043a9a697a397a097a176a295769391739063904395a2
private theorem box5674_6_gram25_checked : box5674_6_gram25.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram23_right = true :=
  Tree.checkToFrom_close_eq box5674_6_gram25_run (by decide +kernel)

def box5674_6_gram23 : Tree 12 := .split 14 0xa29595a2403143919261a120a697a297a09771967693917390737290 3 9 (-186716088383995) box5674_6_gram24 box5674_6_gram25
private theorem box5674_6_gram23_checked : box5674_6_gram23.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram19_right = true :=
  Tree.checkToFrom_split_eq box5674_6_gram23_run box5674_6_gram23_left_eq box5674_6_gram23_right_eq box5674_6_gram24_checked box5674_6_gram25_checked

def box5674_6_gram19 : Tree 12 := .split 7 0xa063a697a3978276769372939063 7 9 (-136507749586644) box5674_6_gram20 box5674_6_gram23
private theorem box5674_6_gram19_checked : box5674_6_gram19.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram18_left = true :=
  Tree.checkToFrom_split_eq box5674_6_gram19_run box5674_6_gram19_left_eq box5674_6_gram19_right_eq box5674_6_gram20_checked box5674_6_gram23_checked

private def box5674_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram18_right.bind (run row5674Orientation.signs 8 0xb396b263b932b396b263b932b396b263a063b932a697a397b3967693b2939063b932))).map Grid.toRows)
private def box5674_6_gram26_run0 : Option (Grid 12) := box5674_6_gram26_run0Rows.map Grid.ofRows
private theorem box5674_6_gram26_run0_eq : (box5674_6_gram18_right.bind (run row5674Orientation.signs 8 0xb396b263b932b396b263b932b396b263a063b932a697a397b3967693b2939063b932)) = box5674_6_gram26_run0 := by decide +kernel

private def box5674_6_gram26_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram26_run0.bind (run row5674Orientation.signs 8 0xb396b263b932b396b263b932b396b263a063))).map Grid.toRows)
private def box5674_6_gram26_run8 : Option (Grid 12) := box5674_6_gram26_run8Rows.map Grid.ofRows
private theorem box5674_6_gram26_run8_eq : (box5674_6_gram26_run0.bind (run row5674Orientation.signs 8 0xb396b263b932b396b263b932b396b263a063)) = box5674_6_gram26_run8 := by decide +kernel

private def box5674_6_gram26_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram26_run8.bind (run row5674Orientation.signs 1 0xb396))).map Grid.toRows)
private def box5674_6_gram26_run16 : Option (Grid 12) := box5674_6_gram26_run16Rows.map Grid.ofRows
private theorem box5674_6_gram26_run16_eq : (box5674_6_gram26_run8.bind (run row5674Orientation.signs 1 0xb396)) = box5674_6_gram26_run16 := by decide +kernel

private theorem box5674_6_gram26_run : box5674_6_gram18_right.bind (run row5674Orientation.signs 17 0xb396b263b932b396b263b932b396b263a063b932a697a397b3967693b2939063b932) = box5674_6_gram26_run16 :=
  run_from_eq row5674Orientation.signs 8 9 0xb396b263b932b396b263b932b396b263a063b932a697a397b3967693b2939063b932 box5674_6_gram26_run0_eq (run_from_eq row5674Orientation.signs 8 1 0xb396b263b932b396b263b932b396b263a063 box5674_6_gram26_run8_eq (box5674_6_gram26_run16_eq))

private def box5674_6_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram26_run16 0 0 7 9 (-136507749586644) false).map Grid.toRows)
private def box5674_6_gram26_left : Option (Grid 12) := box5674_6_gram26_leftRows.map Grid.ofRows
private theorem box5674_6_gram26_left_eq : splitChild? row5674Orientation.signs box5674_6_gram26_run16 0 0 7 9 (-136507749586644) false = box5674_6_gram26_left := by decide +kernel

private def box5674_6_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram26_run16 0 0 7 9 (-136507749586644) true).map Grid.toRows)
private def box5674_6_gram26_right : Option (Grid 12) := box5674_6_gram26_rightRows.map Grid.ofRows
private theorem box5674_6_gram26_right_eq : splitChild? row5674Orientation.signs box5674_6_gram26_run16 0 0 7 9 (-136507749586644) true = box5674_6_gram26_right := by decide +kernel

private def box5674_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram26_left.bind (run row5674Orientation.signs 8 0xa29595a2a120a29595a2a1b3a293b162a397a097b263))).map Grid.toRows)
private def box5674_6_gram27_run0 : Option (Grid 12) := box5674_6_gram27_run0Rows.map Grid.ofRows
private theorem box5674_6_gram27_run0_eq : (box5674_6_gram26_left.bind (run row5674Orientation.signs 8 0xa29595a2a120a29595a2a1b3a293b162a397a097b263)) = box5674_6_gram27_run0 := by decide +kernel

private def box5674_6_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram27_run0.bind (run row5674Orientation.signs 3 0xa29595a2a120))).map Grid.toRows)
private def box5674_6_gram27_run8 : Option (Grid 12) := box5674_6_gram27_run8Rows.map Grid.ofRows
private theorem box5674_6_gram27_run8_eq : (box5674_6_gram27_run0.bind (run row5674Orientation.signs 3 0xa29595a2a120)) = box5674_6_gram27_run8 := by decide +kernel

private theorem box5674_6_gram27_run : box5674_6_gram26_left.bind (run row5674Orientation.signs 11 0xa29595a2a120a29595a2a1b3a293b162a397a097b263) = box5674_6_gram27_run8 :=
  run_from_eq row5674Orientation.signs 8 3 0xa29595a2a120a29595a2a1b3a293b162a397a097b263 box5674_6_gram27_run0_eq (box5674_6_gram27_run8_eq)

private def box5674_6_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram27_run8 0 0 1 9 (41641930874279) false).map Grid.toRows)
private def box5674_6_gram27_left : Option (Grid 12) := box5674_6_gram27_leftRows.map Grid.ofRows
private theorem box5674_6_gram27_left_eq : splitChild? row5674Orientation.signs box5674_6_gram27_run8 0 0 1 9 (41641930874279) false = box5674_6_gram27_left := by decide +kernel

private def box5674_6_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram27_run8 0 0 1 9 (41641930874279) true).map Grid.toRows)
private def box5674_6_gram27_right : Option (Grid 12) := box5674_6_gram27_rightRows.map Grid.ofRows
private theorem box5674_6_gram27_right_eq : splitChild? row5674Orientation.signs box5674_6_gram27_run8 0 0 1 9 (41641930874279) true = box5674_6_gram27_right := by decide +kernel

private def box5674_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram27_left.bind (run row5674Orientation.signs 8 0x329792b672a5a2b3759353b295a2ba52b291a291b9619261b92121305320a120321053a93297b196a194b1847293b24395a2a4925062b932b4326032429192614321427042302130321072a9a2973297b396a29595a27492b93242919261213072a9a2973297a295819495a272a9a297a29595a272a9a297a29595a24290987072a9a297a29595a28041403172a9a295a2937293804395a24391a29140919261))).map Grid.toRows)
private def box5674_6_gram28_run0 : Option (Grid 12) := box5674_6_gram28_run0Rows.map Grid.ofRows
private theorem box5674_6_gram28_run0_eq : (box5674_6_gram27_left.bind (run row5674Orientation.signs 8 0x329792b672a5a2b3759353b295a2ba52b291a291b9619261b92121305320a120321053a93297b196a194b1847293b24395a2a4925062b932b4326032429192614321427042302130321072a9a2973297b396a29595a27492b93242919261213072a9a2973297a295819495a272a9a297a29595a272a9a297a29595a24290987072a9a297a29595a28041403172a9a295a2937293804395a24391a29140919261)) = box5674_6_gram28_run0 := by decide +kernel

private def box5674_6_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram28_run0.bind (run row5674Orientation.signs 8 0x329792b672a5a2b3759353b295a2ba52b291a291b9619261b92121305320a120321053a93297b196a194b1847293b24395a2a4925062b932b4326032429192614321427042302130321072a9a2973297b396a29595a27492b93242919261213072a9a2973297a295819495a272a9a297a29595a272a9a297a29595a24290987072a9a297a29595a28041403172a9a295))).map Grid.toRows)
private def box5674_6_gram28_run8 : Option (Grid 12) := box5674_6_gram28_run8Rows.map Grid.ofRows
private theorem box5674_6_gram28_run8_eq : (box5674_6_gram28_run0.bind (run row5674Orientation.signs 8 0x329792b672a5a2b3759353b295a2ba52b291a291b9619261b92121305320a120321053a93297b196a194b1847293b24395a2a4925062b932b4326032429192614321427042302130321072a9a2973297b396a29595a27492b93242919261213072a9a2973297a295819495a272a9a297a29595a272a9a297a29595a24290987072a9a297a29595a28041403172a9a295)) = box5674_6_gram28_run8 := by decide +kernel

private def box5674_6_gram28_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram28_run8.bind (run row5674Orientation.signs 8 0x329792b672a5a2b3759353b295a2ba52b291a291b9619261b92121305320a120321053a93297b196a194b1847293b24395a2a4925062b932b4326032429192614321427042302130321072a9a2973297b396a29595a27492b93242919261213072a9a2973297a295819495a272a9a297a29595a272a9a297a29595a242909870))).map Grid.toRows)
private def box5674_6_gram28_run16 : Option (Grid 12) := box5674_6_gram28_run16Rows.map Grid.ofRows
private theorem box5674_6_gram28_run16_eq : (box5674_6_gram28_run8.bind (run row5674Orientation.signs 8 0x329792b672a5a2b3759353b295a2ba52b291a291b9619261b92121305320a120321053a93297b196a194b1847293b24395a2a4925062b932b4326032429192614321427042302130321072a9a2973297b396a29595a27492b93242919261213072a9a2973297a295819495a272a9a297a29595a272a9a297a29595a242909870)) = box5674_6_gram28_run16 := by decide +kernel

private def box5674_6_gram28_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram28_run16.bind (run row5674Orientation.signs 8 0x329792b672a5a2b3759353b295a2ba52b291a291b9619261b92121305320a120321053a93297b196a194b1847293b24395a2a4925062b932b4326032429192614321427042302130321072a9a2973297b396a29595a27492b93242919261213072a9a2973297a295819495a272a9a297))).map Grid.toRows)
private def box5674_6_gram28_run24 : Option (Grid 12) := box5674_6_gram28_run24Rows.map Grid.ofRows
private theorem box5674_6_gram28_run24_eq : (box5674_6_gram28_run16.bind (run row5674Orientation.signs 8 0x329792b672a5a2b3759353b295a2ba52b291a291b9619261b92121305320a120321053a93297b196a194b1847293b24395a2a4925062b932b4326032429192614321427042302130321072a9a2973297b396a29595a27492b93242919261213072a9a2973297a295819495a272a9a297)) = box5674_6_gram28_run24 := by decide +kernel

private def box5674_6_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram28_run24.bind (run row5674Orientation.signs 8 0x329792b672a5a2b3759353b295a2ba52b291a291b9619261b92121305320a120321053a93297b196a194b1847293b24395a2a4925062b932b4326032429192614321427042302130321072a9a2973297b396a29595a27492b932429192612130))).map Grid.toRows)
private def box5674_6_gram28_run32 : Option (Grid 12) := box5674_6_gram28_run32Rows.map Grid.ofRows
private theorem box5674_6_gram28_run32_eq : (box5674_6_gram28_run24.bind (run row5674Orientation.signs 8 0x329792b672a5a2b3759353b295a2ba52b291a291b9619261b92121305320a120321053a93297b196a194b1847293b24395a2a4925062b932b4326032429192614321427042302130321072a9a2973297b396a29595a27492b932429192612130)) = box5674_6_gram28_run32 := by decide +kernel

private def box5674_6_gram28_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram28_run32.bind (run row5674Orientation.signs 8 0x329792b672a5a2b3759353b295a2ba52b291a291b9619261b92121305320a120321053a93297b196a194b1847293b24395a2a4925062b932b4326032429192614321427042302130321072a9a2973297))).map Grid.toRows)
private def box5674_6_gram28_run40 : Option (Grid 12) := box5674_6_gram28_run40Rows.map Grid.ofRows
private theorem box5674_6_gram28_run40_eq : (box5674_6_gram28_run32.bind (run row5674Orientation.signs 8 0x329792b672a5a2b3759353b295a2ba52b291a291b9619261b92121305320a120321053a93297b196a194b1847293b24395a2a4925062b932b4326032429192614321427042302130321072a9a2973297)) = box5674_6_gram28_run40 := by decide +kernel

private def box5674_6_gram28_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram28_run40.bind (run row5674Orientation.signs 8 0x329792b672a5a2b3759353b295a2ba52b291a291b9619261b92121305320a120321053a93297b196a194b1847293b24395a2a4925062b932b432603242919261))).map Grid.toRows)
private def box5674_6_gram28_run48 : Option (Grid 12) := box5674_6_gram28_run48Rows.map Grid.ofRows
private theorem box5674_6_gram28_run48_eq : (box5674_6_gram28_run40.bind (run row5674Orientation.signs 8 0x329792b672a5a2b3759353b295a2ba52b291a291b9619261b92121305320a120321053a93297b196a194b1847293b24395a2a4925062b932b432603242919261)) = box5674_6_gram28_run48 := by decide +kernel

private def box5674_6_gram28_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram28_run48.bind (run row5674Orientation.signs 8 0x329792b672a5a2b3759353b295a2ba52b291a291b9619261b92121305320a120321053a93297b196a194b1847293b243))).map Grid.toRows)
private def box5674_6_gram28_run56 : Option (Grid 12) := box5674_6_gram28_run56Rows.map Grid.ofRows
private theorem box5674_6_gram28_run56_eq : (box5674_6_gram28_run48.bind (run row5674Orientation.signs 8 0x329792b672a5a2b3759353b295a2ba52b291a291b9619261b92121305320a120321053a93297b196a194b1847293b243)) = box5674_6_gram28_run56 := by decide +kernel

private def box5674_6_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram28_run56.bind (run row5674Orientation.signs 8 0x329792b672a5a2b3759353b295a2ba52b291a291b9619261b92121305320a120))).map Grid.toRows)
private def box5674_6_gram28_run64 : Option (Grid 12) := box5674_6_gram28_run64Rows.map Grid.ofRows
private theorem box5674_6_gram28_run64_eq : (box5674_6_gram28_run56.bind (run row5674Orientation.signs 8 0x329792b672a5a2b3759353b295a2ba52b291a291b9619261b92121305320a120)) = box5674_6_gram28_run64 := by decide +kernel

private def box5674_6_gram28_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram28_run64.bind (run row5674Orientation.signs 8 0x329792b672a5a2b3759353b295a2ba52))).map Grid.toRows)
private def box5674_6_gram28_run72 : Option (Grid 12) := box5674_6_gram28_run72Rows.map Grid.ofRows
private theorem box5674_6_gram28_run72_eq : (box5674_6_gram28_run64.bind (run row5674Orientation.signs 8 0x329792b672a5a2b3759353b295a2ba52)) = box5674_6_gram28_run72 := by decide +kernel

private theorem box5674_6_gram28_run : box5674_6_gram27_left.bind (run row5674Orientation.signs 80 0x329792b672a5a2b3759353b295a2ba52b291a291b9619261b92121305320a120321053a93297b196a194b1847293b24395a2a4925062b932b4326032429192614321427042302130321072a9a2973297b396a29595a27492b93242919261213072a9a2973297a295819495a272a9a297a29595a272a9a297a29595a24290987072a9a297a29595a28041403172a9a295a2937293804395a24391a29140919261) = box5674_6_gram28_run72 :=
  run_from_eq row5674Orientation.signs 8 72 0x329792b672a5a2b3759353b295a2ba52b291a291b9619261b92121305320a120321053a93297b196a194b1847293b24395a2a4925062b932b4326032429192614321427042302130321072a9a2973297b396a29595a27492b93242919261213072a9a2973297a295819495a272a9a297a29595a272a9a297a29595a24290987072a9a297a29595a28041403172a9a295a2937293804395a24391a29140919261 box5674_6_gram28_run0_eq (run_from_eq row5674Orientation.signs 8 64 0x329792b672a5a2b3759353b295a2ba52b291a291b9619261b92121305320a120321053a93297b196a194b1847293b24395a2a4925062b932b4326032429192614321427042302130321072a9a2973297b396a29595a27492b93242919261213072a9a2973297a295819495a272a9a297a29595a272a9a297a29595a24290987072a9a297a29595a28041403172a9a295 box5674_6_gram28_run8_eq (run_from_eq row5674Orientation.signs 8 56 0x329792b672a5a2b3759353b295a2ba52b291a291b9619261b92121305320a120321053a93297b196a194b1847293b24395a2a4925062b932b4326032429192614321427042302130321072a9a2973297b396a29595a27492b93242919261213072a9a2973297a295819495a272a9a297a29595a272a9a297a29595a242909870 box5674_6_gram28_run16_eq (run_from_eq row5674Orientation.signs 8 48 0x329792b672a5a2b3759353b295a2ba52b291a291b9619261b92121305320a120321053a93297b196a194b1847293b24395a2a4925062b932b4326032429192614321427042302130321072a9a2973297b396a29595a27492b93242919261213072a9a2973297a295819495a272a9a297 box5674_6_gram28_run24_eq (run_from_eq row5674Orientation.signs 8 40 0x329792b672a5a2b3759353b295a2ba52b291a291b9619261b92121305320a120321053a93297b196a194b1847293b24395a2a4925062b932b4326032429192614321427042302130321072a9a2973297b396a29595a27492b932429192612130 box5674_6_gram28_run32_eq (run_from_eq row5674Orientation.signs 8 32 0x329792b672a5a2b3759353b295a2ba52b291a291b9619261b92121305320a120321053a93297b196a194b1847293b24395a2a4925062b932b4326032429192614321427042302130321072a9a2973297 box5674_6_gram28_run40_eq (run_from_eq row5674Orientation.signs 8 24 0x329792b672a5a2b3759353b295a2ba52b291a291b9619261b92121305320a120321053a93297b196a194b1847293b24395a2a4925062b932b432603242919261 box5674_6_gram28_run48_eq (run_from_eq row5674Orientation.signs 8 16 0x329792b672a5a2b3759353b295a2ba52b291a291b9619261b92121305320a120321053a93297b196a194b1847293b243 box5674_6_gram28_run56_eq (run_from_eq row5674Orientation.signs 8 8 0x329792b672a5a2b3759353b295a2ba52b291a291b9619261b92121305320a120 box5674_6_gram28_run64_eq (box5674_6_gram28_run72_eq)))))))))

def box5674_6_gram28 : Tree 12 := .close 80 0x329792b672a5a2b3759353b295a2ba52b291a291b9619261b92121305320a120321053a93297b196a194b1847293b24395a2a4925062b932b4326032429192614321427042302130321072a9a2973297b396a29595a27492b93242919261213072a9a2973297a295819495a272a9a297a29595a272a9a297a29595a24290987072a9a297a29595a28041403172a9a295a2937293804395a24391a29140919261
private theorem box5674_6_gram28_checked : box5674_6_gram28.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram27_left = true :=
  Tree.checkToFrom_close_eq box5674_6_gram28_run (by decide +kernel)

private def box5674_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram27_right.bind (run row5674Orientation.signs 7 0x95a2a29595a2a29595a2a291a193))).map Grid.toRows)
private def box5674_6_gram29_run0 : Option (Grid 12) := box5674_6_gram29_run0Rows.map Grid.ofRows
private theorem box5674_6_gram29_run0_eq : (box5674_6_gram27_right.bind (run row5674Orientation.signs 7 0x95a2a29595a2a29595a2a291a193)) = box5674_6_gram29_run0 := by decide +kernel

private theorem box5674_6_gram29_run : box5674_6_gram27_right.bind (run row5674Orientation.signs 7 0x95a2a29595a2a29595a2a291a193) = box5674_6_gram29_run0 :=
  box5674_6_gram29_run0_eq

private def box5674_6_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram29_run0 0 0 3 9 (-147400396177899) false).map Grid.toRows)
private def box5674_6_gram29_left : Option (Grid 12) := box5674_6_gram29_leftRows.map Grid.ofRows
private theorem box5674_6_gram29_left_eq : splitChild? row5674Orientation.signs box5674_6_gram29_run0 0 0 3 9 (-147400396177899) false = box5674_6_gram29_left := by decide +kernel

private def box5674_6_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram29_run0 0 0 3 9 (-147400396177899) true).map Grid.toRows)
private def box5674_6_gram29_right : Option (Grid 12) := box5674_6_gram29_rightRows.map Grid.ofRows
private theorem box5674_6_gram29_right_eq : splitChild? row5674Orientation.signs box5674_6_gram29_run0 0 0 3 9 (-147400396177899) true = box5674_6_gram29_right := by decide +kernel

private def box5674_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram29_left.bind (run row5674Orientation.signs 8 0xba32ba91b9212130321021b6a295b18495a28192b29182919870b430b396b184a2b38192b062b9326032829180419870b4303210b396b2a3ba93b062b932a2912190a397b3968276b2a3ba937293a19390638043439140919031))).map Grid.toRows)
private def box5674_6_gram30_run0 : Option (Grid 12) := box5674_6_gram30_run0Rows.map Grid.ofRows
private theorem box5674_6_gram30_run0_eq : (box5674_6_gram29_left.bind (run row5674Orientation.signs 8 0xba32ba91b9212130321021b6a295b18495a28192b29182919870b430b396b184a2b38192b062b9326032829180419870b4303210b396b2a3ba93b062b932a2912190a397b3968276b2a3ba937293a19390638043439140919031)) = box5674_6_gram30_run0 := by decide +kernel

private def box5674_6_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram30_run0.bind (run row5674Orientation.signs 8 0xba32ba91b9212130321021b6a295b18495a28192b29182919870b430b396b184a2b38192b062b9326032829180419870b4303210b396b2a3ba93b062b932a2912190a397b3968276b2a3))).map Grid.toRows)
private def box5674_6_gram30_run8 : Option (Grid 12) := box5674_6_gram30_run8Rows.map Grid.ofRows
private theorem box5674_6_gram30_run8_eq : (box5674_6_gram30_run0.bind (run row5674Orientation.signs 8 0xba32ba91b9212130321021b6a295b18495a28192b29182919870b430b396b184a2b38192b062b9326032829180419870b4303210b396b2a3ba93b062b932a2912190a397b3968276b2a3)) = box5674_6_gram30_run8 := by decide +kernel

private def box5674_6_gram30_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram30_run8.bind (run row5674Orientation.signs 8 0xba32ba91b9212130321021b6a295b18495a28192b29182919870b430b396b184a2b38192b062b9326032829180419870b4303210b396b2a3ba93))).map Grid.toRows)
private def box5674_6_gram30_run16 : Option (Grid 12) := box5674_6_gram30_run16Rows.map Grid.ofRows
private theorem box5674_6_gram30_run16_eq : (box5674_6_gram30_run8.bind (run row5674Orientation.signs 8 0xba32ba91b9212130321021b6a295b18495a28192b29182919870b430b396b184a2b38192b062b9326032829180419870b4303210b396b2a3ba93)) = box5674_6_gram30_run16 := by decide +kernel

private def box5674_6_gram30_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram30_run16.bind (run row5674Orientation.signs 8 0xba32ba91b9212130321021b6a295b18495a28192b29182919870b430b396b184a2b38192b062b9326032))).map Grid.toRows)
private def box5674_6_gram30_run24 : Option (Grid 12) := box5674_6_gram30_run24Rows.map Grid.ofRows
private theorem box5674_6_gram30_run24_eq : (box5674_6_gram30_run16.bind (run row5674Orientation.signs 8 0xba32ba91b9212130321021b6a295b18495a28192b29182919870b430b396b184a2b38192b062b9326032)) = box5674_6_gram30_run24 := by decide +kernel

private def box5674_6_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram30_run24.bind (run row5674Orientation.signs 8 0xba32ba91b9212130321021b6a295b18495a28192b29182919870))).map Grid.toRows)
private def box5674_6_gram30_run32 : Option (Grid 12) := box5674_6_gram30_run32Rows.map Grid.ofRows
private theorem box5674_6_gram30_run32_eq : (box5674_6_gram30_run24.bind (run row5674Orientation.signs 8 0xba32ba91b9212130321021b6a295b18495a28192b29182919870)) = box5674_6_gram30_run32 := by decide +kernel

private def box5674_6_gram30_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram30_run32.bind (run row5674Orientation.signs 5 0xba32ba91b92121303210))).map Grid.toRows)
private def box5674_6_gram30_run40 : Option (Grid 12) := box5674_6_gram30_run40Rows.map Grid.ofRows
private theorem box5674_6_gram30_run40_eq : (box5674_6_gram30_run32.bind (run row5674Orientation.signs 5 0xba32ba91b92121303210)) = box5674_6_gram30_run40 := by decide +kernel

private theorem box5674_6_gram30_run : box5674_6_gram29_left.bind (run row5674Orientation.signs 45 0xba32ba91b9212130321021b6a295b18495a28192b29182919870b430b396b184a2b38192b062b9326032829180419870b4303210b396b2a3ba93b062b932a2912190a397b3968276b2a3ba937293a19390638043439140919031) = box5674_6_gram30_run40 :=
  run_from_eq row5674Orientation.signs 8 37 0xba32ba91b9212130321021b6a295b18495a28192b29182919870b430b396b184a2b38192b062b9326032829180419870b4303210b396b2a3ba93b062b932a2912190a397b3968276b2a3ba937293a19390638043439140919031 box5674_6_gram30_run0_eq (run_from_eq row5674Orientation.signs 8 29 0xba32ba91b9212130321021b6a295b18495a28192b29182919870b430b396b184a2b38192b062b9326032829180419870b4303210b396b2a3ba93b062b932a2912190a397b3968276b2a3 box5674_6_gram30_run8_eq (run_from_eq row5674Orientation.signs 8 21 0xba32ba91b9212130321021b6a295b18495a28192b29182919870b430b396b184a2b38192b062b9326032829180419870b4303210b396b2a3ba93 box5674_6_gram30_run16_eq (run_from_eq row5674Orientation.signs 8 13 0xba32ba91b9212130321021b6a295b18495a28192b29182919870b430b396b184a2b38192b062b9326032 box5674_6_gram30_run24_eq (run_from_eq row5674Orientation.signs 8 5 0xba32ba91b9212130321021b6a295b18495a28192b29182919870 box5674_6_gram30_run32_eq (box5674_6_gram30_run40_eq)))))

def box5674_6_gram30 : Tree 12 := .close 45 0xba32ba91b9212130321021b6a295b18495a28192b29182919870b430b396b184a2b38192b062b9326032829180419870b4303210b396b2a3ba93b062b932a2912190a397b3968276b2a3ba937293a19390638043439140919031
private theorem box5674_6_gram30_checked : box5674_6_gram30.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram29_left = true :=
  Tree.checkToFrom_close_eq box5674_6_gram30_run (by decide +kernel)

private def box5674_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram29_right.bind (run row5674Orientation.signs 8 0x329692a5a2b3b2a3b3a2ba5295212130321051a9a295a2b351b3b2a3ba9395a2b162b932a1322130a397b3963296a295a2b3b2a3ba93a293b932))).map Grid.toRows)
private def box5674_6_gram31_run0 : Option (Grid 12) := box5674_6_gram31_run0Rows.map Grid.ofRows
private theorem box5674_6_gram31_run0_eq : (box5674_6_gram29_right.bind (run row5674Orientation.signs 8 0x329692a5a2b3b2a3b3a2ba5295212130321051a9a295a2b351b3b2a3ba9395a2b162b932a1322130a397b3963296a295a2b3b2a3ba93a293b932)) = box5674_6_gram31_run0 := by decide +kernel

private def box5674_6_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram31_run0.bind (run row5674Orientation.signs 8 0x329692a5a2b3b2a3b3a2ba5295212130321051a9a295a2b351b3b2a3ba9395a2b162b932a1322130a397))).map Grid.toRows)
private def box5674_6_gram31_run8 : Option (Grid 12) := box5674_6_gram31_run8Rows.map Grid.ofRows
private theorem box5674_6_gram31_run8_eq : (box5674_6_gram31_run0.bind (run row5674Orientation.signs 8 0x329692a5a2b3b2a3b3a2ba5295212130321051a9a295a2b351b3b2a3ba9395a2b162b932a1322130a397)) = box5674_6_gram31_run8 := by decide +kernel

private def box5674_6_gram31_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram31_run8.bind (run row5674Orientation.signs 8 0x329692a5a2b3b2a3b3a2ba5295212130321051a9a295a2b351b3))).map Grid.toRows)
private def box5674_6_gram31_run16 : Option (Grid 12) := box5674_6_gram31_run16Rows.map Grid.ofRows
private theorem box5674_6_gram31_run16_eq : (box5674_6_gram31_run8.bind (run row5674Orientation.signs 8 0x329692a5a2b3b2a3b3a2ba5295212130321051a9a295a2b351b3)) = box5674_6_gram31_run16 := by decide +kernel

private def box5674_6_gram31_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram31_run16.bind (run row5674Orientation.signs 5 0x329692a5a2b3b2a3b3a2))).map Grid.toRows)
private def box5674_6_gram31_run24 : Option (Grid 12) := box5674_6_gram31_run24Rows.map Grid.ofRows
private theorem box5674_6_gram31_run24_eq : (box5674_6_gram31_run16.bind (run row5674Orientation.signs 5 0x329692a5a2b3b2a3b3a2)) = box5674_6_gram31_run24 := by decide +kernel

private theorem box5674_6_gram31_run : box5674_6_gram29_right.bind (run row5674Orientation.signs 29 0x329692a5a2b3b2a3b3a2ba5295212130321051a9a295a2b351b3b2a3ba9395a2b162b932a1322130a397b3963296a295a2b3b2a3ba93a293b932) = box5674_6_gram31_run24 :=
  run_from_eq row5674Orientation.signs 8 21 0x329692a5a2b3b2a3b3a2ba5295212130321051a9a295a2b351b3b2a3ba9395a2b162b932a1322130a397b3963296a295a2b3b2a3ba93a293b932 box5674_6_gram31_run0_eq (run_from_eq row5674Orientation.signs 8 13 0x329692a5a2b3b2a3b3a2ba5295212130321051a9a295a2b351b3b2a3ba9395a2b162b932a1322130a397 box5674_6_gram31_run8_eq (run_from_eq row5674Orientation.signs 8 5 0x329692a5a2b3b2a3b3a2ba5295212130321051a9a295a2b351b3 box5674_6_gram31_run16_eq (box5674_6_gram31_run24_eq)))

def box5674_6_gram31 : Tree 12 := .close 29 0x329692a5a2b3b2a3b3a2ba5295212130321051a9a295a2b351b3b2a3ba9395a2b162b932a1322130a397b3963296a295a2b3b2a3ba93a293b932
private theorem box5674_6_gram31_checked : box5674_6_gram31.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram29_right = true :=
  Tree.checkToFrom_close_eq box5674_6_gram31_run (by decide +kernel)

def box5674_6_gram29 : Tree 12 := .split 7 0x95a2a29595a2a29595a2a291a193 3 9 (-147400396177899) box5674_6_gram30 box5674_6_gram31
private theorem box5674_6_gram29_checked : box5674_6_gram29.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram27_right = true :=
  Tree.checkToFrom_split_eq box5674_6_gram29_run box5674_6_gram29_left_eq box5674_6_gram29_right_eq box5674_6_gram30_checked box5674_6_gram31_checked

def box5674_6_gram27 : Tree 12 := .split 11 0xa29595a2a120a29595a2a1b3a293b162a397a097b263 1 9 (41641930874279) box5674_6_gram28 box5674_6_gram29
private theorem box5674_6_gram27_checked : box5674_6_gram27.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram26_left = true :=
  Tree.checkToFrom_split_eq box5674_6_gram27_run box5674_6_gram27_left_eq box5674_6_gram27_right_eq box5674_6_gram28_checked box5674_6_gram29_checked

private def box5674_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram26_right.bind (run row5674Orientation.signs 8 0xa29595a2a29595a2a29595a2a295a293b263716395a2a397a297b39676937293b932))).map Grid.toRows)
private def box5674_6_gram32_run0 : Option (Grid 12) := box5674_6_gram32_run0Rows.map Grid.ofRows
private theorem box5674_6_gram32_run0_eq : (box5674_6_gram26_right.bind (run row5674Orientation.signs 8 0xa29595a2a29595a2a29595a2a295a293b263716395a2a397a297b39676937293b932)) = box5674_6_gram32_run0 := by decide +kernel

private def box5674_6_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram32_run0.bind (run row5674Orientation.signs 8 0xa29595a2a29595a2a29595a2a295a293b263))).map Grid.toRows)
private def box5674_6_gram32_run8 : Option (Grid 12) := box5674_6_gram32_run8Rows.map Grid.ofRows
private theorem box5674_6_gram32_run8_eq : (box5674_6_gram32_run0.bind (run row5674Orientation.signs 8 0xa29595a2a29595a2a29595a2a295a293b263)) = box5674_6_gram32_run8 := by decide +kernel

private def box5674_6_gram32_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram32_run8.bind (run row5674Orientation.signs 1 0xa295))).map Grid.toRows)
private def box5674_6_gram32_run16 : Option (Grid 12) := box5674_6_gram32_run16Rows.map Grid.ofRows
private theorem box5674_6_gram32_run16_eq : (box5674_6_gram32_run8.bind (run row5674Orientation.signs 1 0xa295)) = box5674_6_gram32_run16 := by decide +kernel

private theorem box5674_6_gram32_run : box5674_6_gram26_right.bind (run row5674Orientation.signs 17 0xa29595a2a29595a2a29595a2a295a293b263716395a2a397a297b39676937293b932) = box5674_6_gram32_run16 :=
  run_from_eq row5674Orientation.signs 8 9 0xa29595a2a29595a2a29595a2a295a293b263716395a2a397a297b39676937293b932 box5674_6_gram32_run0_eq (run_from_eq row5674Orientation.signs 8 1 0xa29595a2a29595a2a29595a2a295a293b263 box5674_6_gram32_run8_eq (box5674_6_gram32_run16_eq))

private def box5674_6_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram32_run16 0 0 1 9 (41641930874279) false).map Grid.toRows)
private def box5674_6_gram32_left : Option (Grid 12) := box5674_6_gram32_leftRows.map Grid.ofRows
private theorem box5674_6_gram32_left_eq : splitChild? row5674Orientation.signs box5674_6_gram32_run16 0 0 1 9 (41641930874279) false = box5674_6_gram32_left := by decide +kernel

private def box5674_6_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram32_run16 0 0 1 9 (41641930874279) true).map Grid.toRows)
private def box5674_6_gram32_right : Option (Grid 12) := box5674_6_gram32_rightRows.map Grid.ofRows
private theorem box5674_6_gram32_right_eq : splitChild? row5674Orientation.signs box5674_6_gram32_run16 0 0 1 9 (41641930874279) true = box5674_6_gram32_right := by decide +kernel

private def box5674_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram32_left.bind (run row5674Orientation.signs 8 0xa29595a2a291a1b34031b1967196a17343919261))).map Grid.toRows)
private def box5674_6_gram33_run0 : Option (Grid 12) := box5674_6_gram33_run0Rows.map Grid.ofRows
private theorem box5674_6_gram33_run0_eq : (box5674_6_gram32_left.bind (run row5674Orientation.signs 8 0xa29595a2a291a1b34031b1967196a17343919261)) = box5674_6_gram33_run0 := by decide +kernel

private def box5674_6_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram33_run0.bind (run row5674Orientation.signs 2 0xa29595a2))).map Grid.toRows)
private def box5674_6_gram33_run8 : Option (Grid 12) := box5674_6_gram33_run8Rows.map Grid.ofRows
private theorem box5674_6_gram33_run8_eq : (box5674_6_gram33_run0.bind (run row5674Orientation.signs 2 0xa29595a2)) = box5674_6_gram33_run8 := by decide +kernel

private theorem box5674_6_gram33_run : box5674_6_gram32_left.bind (run row5674Orientation.signs 10 0xa29595a2a291a1b34031b1967196a17343919261) = box5674_6_gram33_run8 :=
  run_from_eq row5674Orientation.signs 8 2 0xa29595a2a291a1b34031b1967196a17343919261 box5674_6_gram33_run0_eq (box5674_6_gram33_run8_eq)

private def box5674_6_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram33_run8 0 0 3 9 (-147400396177899) false).map Grid.toRows)
private def box5674_6_gram33_left : Option (Grid 12) := box5674_6_gram33_leftRows.map Grid.ofRows
private theorem box5674_6_gram33_left_eq : splitChild? row5674Orientation.signs box5674_6_gram33_run8 0 0 3 9 (-147400396177899) false = box5674_6_gram33_left := by decide +kernel

private def box5674_6_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram33_run8 0 0 3 9 (-147400396177899) true).map Grid.toRows)
private def box5674_6_gram33_right : Option (Grid 12) := box5674_6_gram33_rightRows.map Grid.ofRows
private theorem box5674_6_gram33_right_eq : splitChild? row5674Orientation.signs box5674_6_gram33_run8 0 0 3 9 (-147400396177899) true = box5674_6_gram33_right := by decide +kernel

private def box5674_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram33_left.bind (run row5674Orientation.signs 8 0x72a5a295729395a2a291759021903210a176a29595a250a2a092a29192612190a697a097a176a69376939063))).map Grid.toRows)
private def box5674_6_gram34_run0 : Option (Grid 12) := box5674_6_gram34_run0Rows.map Grid.ofRows
private theorem box5674_6_gram34_run0_eq : (box5674_6_gram33_left.bind (run row5674Orientation.signs 8 0x72a5a295729395a2a291759021903210a176a29595a250a2a092a29192612190a697a097a176a69376939063)) = box5674_6_gram34_run0 := by decide +kernel

private def box5674_6_gram34_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram34_run0.bind (run row5674Orientation.signs 8 0x72a5a295729395a2a291759021903210a176a29595a250a2a092a291))).map Grid.toRows)
private def box5674_6_gram34_run8 : Option (Grid 12) := box5674_6_gram34_run8Rows.map Grid.ofRows
private theorem box5674_6_gram34_run8_eq : (box5674_6_gram34_run0.bind (run row5674Orientation.signs 8 0x72a5a295729395a2a291759021903210a176a29595a250a2a092a291)) = box5674_6_gram34_run8 := by decide +kernel

private def box5674_6_gram34_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram34_run8.bind (run row5674Orientation.signs 6 0x72a5a295729395a2a2917590))).map Grid.toRows)
private def box5674_6_gram34_run16 : Option (Grid 12) := box5674_6_gram34_run16Rows.map Grid.ofRows
private theorem box5674_6_gram34_run16_eq : (box5674_6_gram34_run8.bind (run row5674Orientation.signs 6 0x72a5a295729395a2a2917590)) = box5674_6_gram34_run16 := by decide +kernel

private theorem box5674_6_gram34_run : box5674_6_gram33_left.bind (run row5674Orientation.signs 22 0x72a5a295729395a2a291759021903210a176a29595a250a2a092a29192612190a697a097a176a69376939063) = box5674_6_gram34_run16 :=
  run_from_eq row5674Orientation.signs 8 14 0x72a5a295729395a2a291759021903210a176a29595a250a2a092a29192612190a697a097a176a69376939063 box5674_6_gram34_run0_eq (run_from_eq row5674Orientation.signs 8 6 0x72a5a295729395a2a291759021903210a176a29595a250a2a092a291 box5674_6_gram34_run8_eq (box5674_6_gram34_run16_eq))

def box5674_6_gram34 : Tree 12 := .close 22 0x72a5a295729395a2a291759021903210a176a29595a250a2a092a29192612190a697a097a176a69376939063
private theorem box5674_6_gram34_checked : box5674_6_gram34.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram33_left = true :=
  Tree.checkToFrom_close_eq box5674_6_gram34_run (by decide +kernel)

private def box5674_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram33_right.bind (run row5674Orientation.signs 8 0xb184b1a2a1928192ba52b432a132a29182414321987042302130a120921042103210a397a197a097b2937193219390636032329140919031))).map Grid.toRows)
private def box5674_6_gram35_run0 : Option (Grid 12) := box5674_6_gram35_run0Rows.map Grid.ofRows
private theorem box5674_6_gram35_run0_eq : (box5674_6_gram33_right.bind (run row5674Orientation.signs 8 0xb184b1a2a1928192ba52b432a132a29182414321987042302130a120921042103210a397a197a097b2937193219390636032329140919031)) = box5674_6_gram35_run0 := by decide +kernel

private def box5674_6_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram35_run0.bind (run row5674Orientation.signs 8 0xb184b1a2a1928192ba52b432a132a29182414321987042302130a120921042103210a397a197a097))).map Grid.toRows)
private def box5674_6_gram35_run8 : Option (Grid 12) := box5674_6_gram35_run8Rows.map Grid.ofRows
private theorem box5674_6_gram35_run8_eq : (box5674_6_gram35_run0.bind (run row5674Orientation.signs 8 0xb184b1a2a1928192ba52b432a132a29182414321987042302130a120921042103210a397a197a097)) = box5674_6_gram35_run8 := by decide +kernel

private def box5674_6_gram35_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram35_run8.bind (run row5674Orientation.signs 8 0xb184b1a2a1928192ba52b432a132a2918241432198704230))).map Grid.toRows)
private def box5674_6_gram35_run16 : Option (Grid 12) := box5674_6_gram35_run16Rows.map Grid.ofRows
private theorem box5674_6_gram35_run16_eq : (box5674_6_gram35_run8.bind (run row5674Orientation.signs 8 0xb184b1a2a1928192ba52b432a132a2918241432198704230)) = box5674_6_gram35_run16 := by decide +kernel

private def box5674_6_gram35_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram35_run16.bind (run row5674Orientation.signs 4 0xb184b1a2a1928192))).map Grid.toRows)
private def box5674_6_gram35_run24 : Option (Grid 12) := box5674_6_gram35_run24Rows.map Grid.ofRows
private theorem box5674_6_gram35_run24_eq : (box5674_6_gram35_run16.bind (run row5674Orientation.signs 4 0xb184b1a2a1928192)) = box5674_6_gram35_run24 := by decide +kernel

private theorem box5674_6_gram35_run : box5674_6_gram33_right.bind (run row5674Orientation.signs 28 0xb184b1a2a1928192ba52b432a132a29182414321987042302130a120921042103210a397a197a097b2937193219390636032329140919031) = box5674_6_gram35_run24 :=
  run_from_eq row5674Orientation.signs 8 20 0xb184b1a2a1928192ba52b432a132a29182414321987042302130a120921042103210a397a197a097b2937193219390636032329140919031 box5674_6_gram35_run0_eq (run_from_eq row5674Orientation.signs 8 12 0xb184b1a2a1928192ba52b432a132a29182414321987042302130a120921042103210a397a197a097 box5674_6_gram35_run8_eq (run_from_eq row5674Orientation.signs 8 4 0xb184b1a2a1928192ba52b432a132a2918241432198704230 box5674_6_gram35_run16_eq (box5674_6_gram35_run24_eq)))

def box5674_6_gram35 : Tree 12 := .close 28 0xb184b1a2a1928192ba52b432a132a29182414321987042302130a120921042103210a397a197a097b2937193219390636032329140919031
private theorem box5674_6_gram35_checked : box5674_6_gram35.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram33_right = true :=
  Tree.checkToFrom_close_eq box5674_6_gram35_run (by decide +kernel)

def box5674_6_gram33 : Tree 12 := .split 10 0xa29595a2a291a1b34031b1967196a17343919261 3 9 (-147400396177899) box5674_6_gram34 box5674_6_gram35
private theorem box5674_6_gram33_checked : box5674_6_gram33.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram32_left = true :=
  Tree.checkToFrom_split_eq box5674_6_gram33_run box5674_6_gram33_left_eq box5674_6_gram33_right_eq box5674_6_gram34_checked box5674_6_gram35_checked

private theorem box5674_6_gram36_run : box5674_6_gram32_right.bind (run row5674Orientation.signs 0 0x0) = box5674_6_gram32_right :=
  run_from_zero row5674Orientation.signs 0 box5674_6_gram32_right

private def box5674_6_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram32_right 0 0 3 9 (-147400396177899) false).map Grid.toRows)
private def box5674_6_gram36_left : Option (Grid 12) := box5674_6_gram36_leftRows.map Grid.ofRows
private theorem box5674_6_gram36_left_eq : splitChild? row5674Orientation.signs box5674_6_gram32_right 0 0 3 9 (-147400396177899) false = box5674_6_gram36_left := by decide +kernel

private def box5674_6_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram32_right 0 0 3 9 (-147400396177899) true).map Grid.toRows)
private def box5674_6_gram36_right : Option (Grid 12) := box5674_6_gram36_rightRows.map Grid.ofRows
private theorem box5674_6_gram36_right_eq : splitChild? row5674Orientation.signs box5674_6_gram32_right 0 0 3 9 (-147400396177899) true = box5674_6_gram36_right := by decide +kernel

private def box5674_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram36_left.bind (run row5674Orientation.signs 8 0xb261213061203210329721b672a5b1847293b24381926072b162b432b29182914291926142302130a2973297b39672a5a295b184b9327590b430b0a6b39681947293b26395a2b0625062b9326032a291429098703210b396a176a295716395a2a291326180412190a697a0978276a176a6937693a19390638043439140919031))).map Grid.toRows)
private def box5674_6_gram37_run0 : Option (Grid 12) := box5674_6_gram37_run0Rows.map Grid.ofRows
private theorem box5674_6_gram37_run0_eq : (box5674_6_gram36_left.bind (run row5674Orientation.signs 8 0xb261213061203210329721b672a5b1847293b24381926072b162b432b29182914291926142302130a2973297b39672a5a295b184b9327590b430b0a6b39681947293b26395a2b0625062b9326032a291429098703210b396a176a295716395a2a291326180412190a697a0978276a176a6937693a19390638043439140919031)) = box5674_6_gram37_run0 := by decide +kernel

private def box5674_6_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram37_run0.bind (run row5674Orientation.signs 8 0xb261213061203210329721b672a5b1847293b24381926072b162b432b29182914291926142302130a2973297b39672a5a295b184b9327590b430b0a6b39681947293b26395a2b0625062b9326032a291429098703210b396a176a295716395a2a291326180412190a697a0978276a176))).map Grid.toRows)
private def box5674_6_gram37_run8 : Option (Grid 12) := box5674_6_gram37_run8Rows.map Grid.ofRows
private theorem box5674_6_gram37_run8_eq : (box5674_6_gram37_run0.bind (run row5674Orientation.signs 8 0xb261213061203210329721b672a5b1847293b24381926072b162b432b29182914291926142302130a2973297b39672a5a295b184b9327590b430b0a6b39681947293b26395a2b0625062b9326032a291429098703210b396a176a295716395a2a291326180412190a697a0978276a176)) = box5674_6_gram37_run8 := by decide +kernel

private def box5674_6_gram37_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram37_run8.bind (run row5674Orientation.signs 8 0xb261213061203210329721b672a5b1847293b24381926072b162b432b29182914291926142302130a2973297b39672a5a295b184b9327590b430b0a6b39681947293b26395a2b0625062b9326032a291429098703210b396a176a295716395a2))).map Grid.toRows)
private def box5674_6_gram37_run16 : Option (Grid 12) := box5674_6_gram37_run16Rows.map Grid.ofRows
private theorem box5674_6_gram37_run16_eq : (box5674_6_gram37_run8.bind (run row5674Orientation.signs 8 0xb261213061203210329721b672a5b1847293b24381926072b162b432b29182914291926142302130a2973297b39672a5a295b184b9327590b430b0a6b39681947293b26395a2b0625062b9326032a291429098703210b396a176a295716395a2)) = box5674_6_gram37_run16 := by decide +kernel

private def box5674_6_gram37_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram37_run16.bind (run row5674Orientation.signs 8 0xb261213061203210329721b672a5b1847293b24381926072b162b432b29182914291926142302130a2973297b39672a5a295b184b9327590b430b0a6b39681947293b26395a2b0625062b9326032a291))).map Grid.toRows)
private def box5674_6_gram37_run24 : Option (Grid 12) := box5674_6_gram37_run24Rows.map Grid.ofRows
private theorem box5674_6_gram37_run24_eq : (box5674_6_gram37_run16.bind (run row5674Orientation.signs 8 0xb261213061203210329721b672a5b1847293b24381926072b162b432b29182914291926142302130a2973297b39672a5a295b184b9327590b430b0a6b39681947293b26395a2b0625062b9326032a291)) = box5674_6_gram37_run24 := by decide +kernel

private def box5674_6_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram37_run24.bind (run row5674Orientation.signs 8 0xb261213061203210329721b672a5b1847293b24381926072b162b432b29182914291926142302130a2973297b39672a5a295b184b9327590b430b0a6b3968194))).map Grid.toRows)
private def box5674_6_gram37_run32 : Option (Grid 12) := box5674_6_gram37_run32Rows.map Grid.ofRows
private theorem box5674_6_gram37_run32_eq : (box5674_6_gram37_run24.bind (run row5674Orientation.signs 8 0xb261213061203210329721b672a5b1847293b24381926072b162b432b29182914291926142302130a2973297b39672a5a295b184b9327590b430b0a6b3968194)) = box5674_6_gram37_run32 := by decide +kernel

private def box5674_6_gram37_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram37_run32.bind (run row5674Orientation.signs 8 0xb261213061203210329721b672a5b1847293b24381926072b162b432b29182914291926142302130a2973297b39672a5))).map Grid.toRows)
private def box5674_6_gram37_run40 : Option (Grid 12) := box5674_6_gram37_run40Rows.map Grid.ofRows
private theorem box5674_6_gram37_run40_eq : (box5674_6_gram37_run32.bind (run row5674Orientation.signs 8 0xb261213061203210329721b672a5b1847293b24381926072b162b432b29182914291926142302130a2973297b39672a5)) = box5674_6_gram37_run40 := by decide +kernel

private def box5674_6_gram37_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram37_run40.bind (run row5674Orientation.signs 8 0xb261213061203210329721b672a5b1847293b24381926072b162b432b2918291))).map Grid.toRows)
private def box5674_6_gram37_run48 : Option (Grid 12) := box5674_6_gram37_run48Rows.map Grid.ofRows
private theorem box5674_6_gram37_run48_eq : (box5674_6_gram37_run40.bind (run row5674Orientation.signs 8 0xb261213061203210329721b672a5b1847293b24381926072b162b432b2918291)) = box5674_6_gram37_run48 := by decide +kernel

private def box5674_6_gram37_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram37_run48.bind (run row5674Orientation.signs 8 0xb261213061203210329721b672a5b184))).map Grid.toRows)
private def box5674_6_gram37_run56 : Option (Grid 12) := box5674_6_gram37_run56Rows.map Grid.ofRows
private theorem box5674_6_gram37_run56_eq : (box5674_6_gram37_run48.bind (run row5674Orientation.signs 8 0xb261213061203210329721b672a5b184)) = box5674_6_gram37_run56 := by decide +kernel

private theorem box5674_6_gram37_run : box5674_6_gram36_left.bind (run row5674Orientation.signs 64 0xb261213061203210329721b672a5b1847293b24381926072b162b432b29182914291926142302130a2973297b39672a5a295b184b9327590b430b0a6b39681947293b26395a2b0625062b9326032a291429098703210b396a176a295716395a2a291326180412190a697a0978276a176a6937693a19390638043439140919031) = box5674_6_gram37_run56 :=
  run_from_eq row5674Orientation.signs 8 56 0xb261213061203210329721b672a5b1847293b24381926072b162b432b29182914291926142302130a2973297b39672a5a295b184b9327590b430b0a6b39681947293b26395a2b0625062b9326032a291429098703210b396a176a295716395a2a291326180412190a697a0978276a176a6937693a19390638043439140919031 box5674_6_gram37_run0_eq (run_from_eq row5674Orientation.signs 8 48 0xb261213061203210329721b672a5b1847293b24381926072b162b432b29182914291926142302130a2973297b39672a5a295b184b9327590b430b0a6b39681947293b26395a2b0625062b9326032a291429098703210b396a176a295716395a2a291326180412190a697a0978276a176 box5674_6_gram37_run8_eq (run_from_eq row5674Orientation.signs 8 40 0xb261213061203210329721b672a5b1847293b24381926072b162b432b29182914291926142302130a2973297b39672a5a295b184b9327590b430b0a6b39681947293b26395a2b0625062b9326032a291429098703210b396a176a295716395a2 box5674_6_gram37_run16_eq (run_from_eq row5674Orientation.signs 8 32 0xb261213061203210329721b672a5b1847293b24381926072b162b432b29182914291926142302130a2973297b39672a5a295b184b9327590b430b0a6b39681947293b26395a2b0625062b9326032a291 box5674_6_gram37_run24_eq (run_from_eq row5674Orientation.signs 8 24 0xb261213061203210329721b672a5b1847293b24381926072b162b432b29182914291926142302130a2973297b39672a5a295b184b9327590b430b0a6b3968194 box5674_6_gram37_run32_eq (run_from_eq row5674Orientation.signs 8 16 0xb261213061203210329721b672a5b1847293b24381926072b162b432b29182914291926142302130a2973297b39672a5 box5674_6_gram37_run40_eq (run_from_eq row5674Orientation.signs 8 8 0xb261213061203210329721b672a5b1847293b24381926072b162b432b2918291 box5674_6_gram37_run48_eq (box5674_6_gram37_run56_eq)))))))

def box5674_6_gram37 : Tree 12 := .close 64 0xb261213061203210329721b672a5b1847293b24381926072b162b432b29182914291926142302130a2973297b39672a5a295b184b9327590b430b0a6b39681947293b26395a2b0625062b9326032a291429098703210b396a176a295716395a2a291326180412190a697a0978276a176a6937693a19390638043439140919031
private theorem box5674_6_gram37_checked : box5674_6_gram37.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram36_left = true :=
  Tree.checkToFrom_close_eq box5674_6_gram37_run (by decide +kernel)

private def box5674_6_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram36_right.bind (run row5674Orientation.signs 8 0x72a992a792a572a5a2957293927395a2a2919261952175902130321051a9329772a5a295a2b3a1b351b3b2a3ba937293906395a2b1625062b932a132603292617590213032103297b39672a5a295a2b3b2a3ba937293906395a25062b9326032759021303210b396a295a2b3b2a3ba93906395a25062b932603221303210b396a295a2b3b2a3ba93a29395a2b9322130a397b3963296b293a293a193b932))).map Grid.toRows)
private def box5674_6_gram38_run0 : Option (Grid 12) := box5674_6_gram38_run0Rows.map Grid.ofRows
private theorem box5674_6_gram38_run0_eq : (box5674_6_gram36_right.bind (run row5674Orientation.signs 8 0x72a992a792a572a5a2957293927395a2a2919261952175902130321051a9329772a5a295a2b3a1b351b3b2a3ba937293906395a2b1625062b932a132603292617590213032103297b39672a5a295a2b3b2a3ba937293906395a25062b9326032759021303210b396a295a2b3b2a3ba93906395a25062b932603221303210b396a295a2b3b2a3ba93a29395a2b9322130a397b3963296b293a293a193b932)) = box5674_6_gram38_run0 := by decide +kernel

private def box5674_6_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram38_run0.bind (run row5674Orientation.signs 8 0x72a992a792a572a5a2957293927395a2a2919261952175902130321051a9329772a5a295a2b3a1b351b3b2a3ba937293906395a2b1625062b932a132603292617590213032103297b39672a5a295a2b3b2a3ba937293906395a25062b9326032759021303210b396a295a2b3b2a3ba93906395a25062b932603221303210b396a295a2b3b2a3ba93a29395a2b932))).map Grid.toRows)
private def box5674_6_gram38_run8 : Option (Grid 12) := box5674_6_gram38_run8Rows.map Grid.ofRows
private theorem box5674_6_gram38_run8_eq : (box5674_6_gram38_run0.bind (run row5674Orientation.signs 8 0x72a992a792a572a5a2957293927395a2a2919261952175902130321051a9329772a5a295a2b3a1b351b3b2a3ba937293906395a2b1625062b932a132603292617590213032103297b39672a5a295a2b3b2a3ba937293906395a25062b9326032759021303210b396a295a2b3b2a3ba93906395a25062b932603221303210b396a295a2b3b2a3ba93a29395a2b932)) = box5674_6_gram38_run8 := by decide +kernel

private def box5674_6_gram38_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram38_run8.bind (run row5674Orientation.signs 8 0x72a992a792a572a5a2957293927395a2a2919261952175902130321051a9329772a5a295a2b3a1b351b3b2a3ba937293906395a2b1625062b932a132603292617590213032103297b39672a5a295a2b3b2a3ba937293906395a25062b9326032759021303210b396a295a2b3b2a3ba93906395a25062b932603221303210))).map Grid.toRows)
private def box5674_6_gram38_run16 : Option (Grid 12) := box5674_6_gram38_run16Rows.map Grid.ofRows
private theorem box5674_6_gram38_run16_eq : (box5674_6_gram38_run8.bind (run row5674Orientation.signs 8 0x72a992a792a572a5a2957293927395a2a2919261952175902130321051a9329772a5a295a2b3a1b351b3b2a3ba937293906395a2b1625062b932a132603292617590213032103297b39672a5a295a2b3b2a3ba937293906395a25062b9326032759021303210b396a295a2b3b2a3ba93906395a25062b932603221303210)) = box5674_6_gram38_run16 := by decide +kernel

private def box5674_6_gram38_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram38_run16.bind (run row5674Orientation.signs 8 0x72a992a792a572a5a2957293927395a2a2919261952175902130321051a9329772a5a295a2b3a1b351b3b2a3ba937293906395a2b1625062b932a132603292617590213032103297b39672a5a295a2b3b2a3ba937293906395a25062b9326032759021303210b396a295a2b3b2a3))).map Grid.toRows)
private def box5674_6_gram38_run24 : Option (Grid 12) := box5674_6_gram38_run24Rows.map Grid.ofRows
private theorem box5674_6_gram38_run24_eq : (box5674_6_gram38_run16.bind (run row5674Orientation.signs 8 0x72a992a792a572a5a2957293927395a2a2919261952175902130321051a9329772a5a295a2b3a1b351b3b2a3ba937293906395a2b1625062b932a132603292617590213032103297b39672a5a295a2b3b2a3ba937293906395a25062b9326032759021303210b396a295a2b3b2a3)) = box5674_6_gram38_run24 := by decide +kernel

private def box5674_6_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram38_run24.bind (run row5674Orientation.signs 8 0x72a992a792a572a5a2957293927395a2a2919261952175902130321051a9329772a5a295a2b3a1b351b3b2a3ba937293906395a2b1625062b932a132603292617590213032103297b39672a5a295a2b3b2a3ba937293906395a25062b932))).map Grid.toRows)
private def box5674_6_gram38_run32 : Option (Grid 12) := box5674_6_gram38_run32Rows.map Grid.ofRows
private theorem box5674_6_gram38_run32_eq : (box5674_6_gram38_run24.bind (run row5674Orientation.signs 8 0x72a992a792a572a5a2957293927395a2a2919261952175902130321051a9329772a5a295a2b3a1b351b3b2a3ba937293906395a2b1625062b932a132603292617590213032103297b39672a5a295a2b3b2a3ba937293906395a25062b932)) = box5674_6_gram38_run32 := by decide +kernel

private def box5674_6_gram38_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram38_run32.bind (run row5674Orientation.signs 8 0x72a992a792a572a5a2957293927395a2a2919261952175902130321051a9329772a5a295a2b3a1b351b3b2a3ba937293906395a2b1625062b932a132603292617590213032103297b39672a5a295))).map Grid.toRows)
private def box5674_6_gram38_run40 : Option (Grid 12) := box5674_6_gram38_run40Rows.map Grid.ofRows
private theorem box5674_6_gram38_run40_eq : (box5674_6_gram38_run32.bind (run row5674Orientation.signs 8 0x72a992a792a572a5a2957293927395a2a2919261952175902130321051a9329772a5a295a2b3a1b351b3b2a3ba937293906395a2b1625062b932a132603292617590213032103297b39672a5a295)) = box5674_6_gram38_run40 := by decide +kernel

private def box5674_6_gram38_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram38_run40.bind (run row5674Orientation.signs 8 0x72a992a792a572a5a2957293927395a2a2919261952175902130321051a9329772a5a295a2b3a1b351b3b2a3ba937293906395a2b1625062b932a1326032))).map Grid.toRows)
private def box5674_6_gram38_run48 : Option (Grid 12) := box5674_6_gram38_run48Rows.map Grid.ofRows
private theorem box5674_6_gram38_run48_eq : (box5674_6_gram38_run40.bind (run row5674Orientation.signs 8 0x72a992a792a572a5a2957293927395a2a2919261952175902130321051a9329772a5a295a2b3a1b351b3b2a3ba937293906395a2b1625062b932a1326032)) = box5674_6_gram38_run48 := by decide +kernel

private def box5674_6_gram38_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram38_run48.bind (run row5674Orientation.signs 8 0x72a992a792a572a5a2957293927395a2a2919261952175902130321051a9329772a5a295a2b3a1b351b3b2a3ba93))).map Grid.toRows)
private def box5674_6_gram38_run56 : Option (Grid 12) := box5674_6_gram38_run56Rows.map Grid.ofRows
private theorem box5674_6_gram38_run56_eq : (box5674_6_gram38_run48.bind (run row5674Orientation.signs 8 0x72a992a792a572a5a2957293927395a2a2919261952175902130321051a9329772a5a295a2b3a1b351b3b2a3ba93)) = box5674_6_gram38_run56 := by decide +kernel

private def box5674_6_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram38_run56.bind (run row5674Orientation.signs 8 0x72a992a792a572a5a2957293927395a2a2919261952175902130321051a9))).map Grid.toRows)
private def box5674_6_gram38_run64 : Option (Grid 12) := box5674_6_gram38_run64Rows.map Grid.ofRows
private theorem box5674_6_gram38_run64_eq : (box5674_6_gram38_run56.bind (run row5674Orientation.signs 8 0x72a992a792a572a5a2957293927395a2a2919261952175902130321051a9)) = box5674_6_gram38_run64 := by decide +kernel

private def box5674_6_gram38_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram38_run64.bind (run row5674Orientation.signs 7 0x72a992a792a572a5a29572939273))).map Grid.toRows)
private def box5674_6_gram38_run72 : Option (Grid 12) := box5674_6_gram38_run72Rows.map Grid.ofRows
private theorem box5674_6_gram38_run72_eq : (box5674_6_gram38_run64.bind (run row5674Orientation.signs 7 0x72a992a792a572a5a29572939273)) = box5674_6_gram38_run72 := by decide +kernel

private theorem box5674_6_gram38_run : box5674_6_gram36_right.bind (run row5674Orientation.signs 79 0x72a992a792a572a5a2957293927395a2a2919261952175902130321051a9329772a5a295a2b3a1b351b3b2a3ba937293906395a2b1625062b932a132603292617590213032103297b39672a5a295a2b3b2a3ba937293906395a25062b9326032759021303210b396a295a2b3b2a3ba93906395a25062b932603221303210b396a295a2b3b2a3ba93a29395a2b9322130a397b3963296b293a293a193b932) = box5674_6_gram38_run72 :=
  run_from_eq row5674Orientation.signs 8 71 0x72a992a792a572a5a2957293927395a2a2919261952175902130321051a9329772a5a295a2b3a1b351b3b2a3ba937293906395a2b1625062b932a132603292617590213032103297b39672a5a295a2b3b2a3ba937293906395a25062b9326032759021303210b396a295a2b3b2a3ba93906395a25062b932603221303210b396a295a2b3b2a3ba93a29395a2b9322130a397b3963296b293a293a193b932 box5674_6_gram38_run0_eq (run_from_eq row5674Orientation.signs 8 63 0x72a992a792a572a5a2957293927395a2a2919261952175902130321051a9329772a5a295a2b3a1b351b3b2a3ba937293906395a2b1625062b932a132603292617590213032103297b39672a5a295a2b3b2a3ba937293906395a25062b9326032759021303210b396a295a2b3b2a3ba93906395a25062b932603221303210b396a295a2b3b2a3ba93a29395a2b932 box5674_6_gram38_run8_eq (run_from_eq row5674Orientation.signs 8 55 0x72a992a792a572a5a2957293927395a2a2919261952175902130321051a9329772a5a295a2b3a1b351b3b2a3ba937293906395a2b1625062b932a132603292617590213032103297b39672a5a295a2b3b2a3ba937293906395a25062b9326032759021303210b396a295a2b3b2a3ba93906395a25062b932603221303210 box5674_6_gram38_run16_eq (run_from_eq row5674Orientation.signs 8 47 0x72a992a792a572a5a2957293927395a2a2919261952175902130321051a9329772a5a295a2b3a1b351b3b2a3ba937293906395a2b1625062b932a132603292617590213032103297b39672a5a295a2b3b2a3ba937293906395a25062b9326032759021303210b396a295a2b3b2a3 box5674_6_gram38_run24_eq (run_from_eq row5674Orientation.signs 8 39 0x72a992a792a572a5a2957293927395a2a2919261952175902130321051a9329772a5a295a2b3a1b351b3b2a3ba937293906395a2b1625062b932a132603292617590213032103297b39672a5a295a2b3b2a3ba937293906395a25062b932 box5674_6_gram38_run32_eq (run_from_eq row5674Orientation.signs 8 31 0x72a992a792a572a5a2957293927395a2a2919261952175902130321051a9329772a5a295a2b3a1b351b3b2a3ba937293906395a2b1625062b932a132603292617590213032103297b39672a5a295 box5674_6_gram38_run40_eq (run_from_eq row5674Orientation.signs 8 23 0x72a992a792a572a5a2957293927395a2a2919261952175902130321051a9329772a5a295a2b3a1b351b3b2a3ba937293906395a2b1625062b932a1326032 box5674_6_gram38_run48_eq (run_from_eq row5674Orientation.signs 8 15 0x72a992a792a572a5a2957293927395a2a2919261952175902130321051a9329772a5a295a2b3a1b351b3b2a3ba93 box5674_6_gram38_run56_eq (run_from_eq row5674Orientation.signs 8 7 0x72a992a792a572a5a2957293927395a2a2919261952175902130321051a9 box5674_6_gram38_run64_eq (box5674_6_gram38_run72_eq)))))))))

def box5674_6_gram38 : Tree 12 := .close 79 0x72a992a792a572a5a2957293927395a2a2919261952175902130321051a9329772a5a295a2b3a1b351b3b2a3ba937293906395a2b1625062b932a132603292617590213032103297b39672a5a295a2b3b2a3ba937293906395a25062b9326032759021303210b396a295a2b3b2a3ba93906395a25062b932603221303210b396a295a2b3b2a3ba93a29395a2b9322130a397b3963296b293a293a193b932
private theorem box5674_6_gram38_checked : box5674_6_gram38.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram36_right = true :=
  Tree.checkToFrom_close_eq box5674_6_gram38_run (by decide +kernel)

def box5674_6_gram36 : Tree 12 := .split 0 0x0 3 9 (-147400396177899) box5674_6_gram37 box5674_6_gram38
private theorem box5674_6_gram36_checked : box5674_6_gram36.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram32_right = true :=
  Tree.checkToFrom_split_eq box5674_6_gram36_run box5674_6_gram36_left_eq box5674_6_gram36_right_eq box5674_6_gram37_checked box5674_6_gram38_checked

def box5674_6_gram32 : Tree 12 := .split 17 0xa29595a2a29595a2a29595a2a295a293b263716395a2a397a297b39676937293b932 1 9 (41641930874279) box5674_6_gram33 box5674_6_gram36
private theorem box5674_6_gram32_checked : box5674_6_gram32.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram26_right = true :=
  Tree.checkToFrom_split_eq box5674_6_gram32_run box5674_6_gram32_left_eq box5674_6_gram32_right_eq box5674_6_gram33_checked box5674_6_gram36_checked

def box5674_6_gram26 : Tree 12 := .split 17 0xb396b263b932b396b263b932b396b263a063b932a697a397b3967693b2939063b932 7 9 (-136507749586644) box5674_6_gram27 box5674_6_gram32
private theorem box5674_6_gram26_checked : box5674_6_gram26.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram18_right = true :=
  Tree.checkToFrom_split_eq box5674_6_gram26_run box5674_6_gram26_left_eq box5674_6_gram26_right_eq box5674_6_gram27_checked box5674_6_gram32_checked

def box5674_6_gram18 : Tree 12 := .split 0 0x0 3 9 (-167058242280947) box5674_6_gram19 box5674_6_gram26
private theorem box5674_6_gram18_checked : box5674_6_gram18.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram17_left = true :=
  Tree.checkToFrom_split_eq box5674_6_gram18_run box5674_6_gram18_left_eq box5674_6_gram18_right_eq box5674_6_gram19_checked box5674_6_gram26_checked

private theorem box5674_6_gram39_run : box5674_6_gram17_right.bind (run row5674Orientation.signs 0 0x0) = box5674_6_gram17_right :=
  run_from_zero row5674Orientation.signs 0 box5674_6_gram17_right

private def box5674_6_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram17_right 0 0 3 9 (-157686829824198) false).map Grid.toRows)
private def box5674_6_gram39_left : Option (Grid 12) := box5674_6_gram39_leftRows.map Grid.ofRows
private theorem box5674_6_gram39_left_eq : splitChild? row5674Orientation.signs box5674_6_gram17_right 0 0 3 9 (-157686829824198) false = box5674_6_gram39_left := by decide +kernel

private def box5674_6_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram17_right 0 0 3 9 (-157686829824198) true).map Grid.toRows)
private def box5674_6_gram39_right : Option (Grid 12) := box5674_6_gram39_rightRows.map Grid.ofRows
private theorem box5674_6_gram39_right_eq : splitChild? row5674Orientation.signs box5674_6_gram17_right 0 0 3 9 (-157686829824198) true = box5674_6_gram39_right := by decide +kernel

private def box5674_6_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram39_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_6_gram40_run0 : Option (Grid 12) := box5674_6_gram40_run0Rows.map Grid.ofRows
private theorem box5674_6_gram40_run0_eq : (box5674_6_gram39_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_6_gram40_run0 := by decide +kernel

private theorem box5674_6_gram40_run : box5674_6_gram39_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_6_gram40_run0 :=
  box5674_6_gram40_run0_eq

def box5674_6_gram40 : Tree 12 := .close 1 0x9031
private theorem box5674_6_gram40_checked : box5674_6_gram40.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram39_left = true :=
  Tree.checkToFrom_close_eq box5674_6_gram40_run (by decide +kernel)

private def box5674_6_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram39_right.bind (run row5674Orientation.signs 8 0x8041b396b93240918276b29372939063))).map Grid.toRows)
private def box5674_6_gram41_run0 : Option (Grid 12) := box5674_6_gram41_run0Rows.map Grid.ofRows
private theorem box5674_6_gram41_run0_eq : (box5674_6_gram39_right.bind (run row5674Orientation.signs 8 0x8041b396b93240918276b29372939063)) = box5674_6_gram41_run0 := by decide +kernel

private theorem box5674_6_gram41_run : box5674_6_gram39_right.bind (run row5674Orientation.signs 8 0x8041b396b93240918276b29372939063) = box5674_6_gram41_run0 :=
  box5674_6_gram41_run0_eq

private def box5674_6_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram41_run0 0 0 7 9 (-136507749586644) false).map Grid.toRows)
private def box5674_6_gram41_left : Option (Grid 12) := box5674_6_gram41_leftRows.map Grid.ofRows
private theorem box5674_6_gram41_left_eq : splitChild? row5674Orientation.signs box5674_6_gram41_run0 0 0 7 9 (-136507749586644) false = box5674_6_gram41_left := by decide +kernel

private def box5674_6_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram41_run0 0 0 7 9 (-136507749586644) true).map Grid.toRows)
private def box5674_6_gram41_right : Option (Grid 12) := box5674_6_gram41_rightRows.map Grid.ofRows
private theorem box5674_6_gram41_right_eq : splitChild? row5674Orientation.signs box5674_6_gram41_run0 0 0 7 9 (-136507749586644) true = box5674_6_gram41_right := by decide +kernel

private def box5674_6_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram41_left.bind (run row5674Orientation.signs 8 0xb396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a3ba9395a2b932b396a295a2b3b2a3ba9395a2b932a295a2b3b2a3ba93a29395b8a3978276769381929870))).map Grid.toRows)
private def box5674_6_gram42_run0 : Option (Grid 12) := box5674_6_gram42_run0Rows.map Grid.ofRows
private theorem box5674_6_gram42_run0_eq : (box5674_6_gram41_left.bind (run row5674Orientation.signs 8 0xb396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a3ba9395a2b932b396a295a2b3b2a3ba9395a2b932a295a2b3b2a3ba93a29395b8a3978276769381929870)) = box5674_6_gram42_run0 := by decide +kernel

private def box5674_6_gram42_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram42_run0.bind (run row5674Orientation.signs 8 0xb396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a3ba9395a2b932b396a295a2b3b2a3ba9395a2b932a295a2b3b2a3))).map Grid.toRows)
private def box5674_6_gram42_run8 : Option (Grid 12) := box5674_6_gram42_run8Rows.map Grid.ofRows
private theorem box5674_6_gram42_run8_eq : (box5674_6_gram42_run0.bind (run row5674Orientation.signs 8 0xb396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a3ba9395a2b932b396a295a2b3b2a3ba9395a2b932a295a2b3b2a3)) = box5674_6_gram42_run8 := by decide +kernel

private def box5674_6_gram42_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram42_run8.bind (run row5674Orientation.signs 8 0xb396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a3ba9395a2b932b396a295))).map Grid.toRows)
private def box5674_6_gram42_run16 : Option (Grid 12) := box5674_6_gram42_run16Rows.map Grid.ofRows
private theorem box5674_6_gram42_run16_eq : (box5674_6_gram42_run8.bind (run row5674Orientation.signs 8 0xb396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a3ba9395a2b932b396a295)) = box5674_6_gram42_run16 := by decide +kernel

private def box5674_6_gram42_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram42_run16.bind (run row5674Orientation.signs 8 0xb396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396))).map Grid.toRows)
private def box5674_6_gram42_run24 : Option (Grid 12) := box5674_6_gram42_run24Rows.map Grid.ofRows
private theorem box5674_6_gram42_run24_eq : (box5674_6_gram42_run16.bind (run row5674Orientation.signs 8 0xb396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396)) = box5674_6_gram42_run24 := by decide +kernel

private def box5674_6_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram42_run24.bind (run row5674Orientation.signs 8 0xb396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932))).map Grid.toRows)
private def box5674_6_gram42_run32 : Option (Grid 12) := box5674_6_gram42_run32Rows.map Grid.ofRows
private theorem box5674_6_gram42_run32_eq : (box5674_6_gram42_run24.bind (run row5674Orientation.signs 8 0xb396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932)) = box5674_6_gram42_run32 := by decide +kernel

private def box5674_6_gram42_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram42_run32.bind (run row5674Orientation.signs 8 0xb396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52))).map Grid.toRows)
private def box5674_6_gram42_run40 : Option (Grid 12) := box5674_6_gram42_run40Rows.map Grid.ofRows
private theorem box5674_6_gram42_run40_eq : (box5674_6_gram42_run32.bind (run row5674Orientation.signs 8 0xb396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52)) = box5674_6_gram42_run40 := by decide +kernel

private def box5674_6_gram42_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram42_run40.bind (run row5674Orientation.signs 8 0xb396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2))).map Grid.toRows)
private def box5674_6_gram42_run48 : Option (Grid 12) := box5674_6_gram42_run48Rows.map Grid.ofRows
private theorem box5674_6_gram42_run48_eq : (box5674_6_gram42_run40.bind (run row5674Orientation.signs 8 0xb396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2)) = box5674_6_gram42_run48 := by decide +kernel

private def box5674_6_gram42_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram42_run48.bind (run row5674Orientation.signs 8 0xb396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a3))).map Grid.toRows)
private def box5674_6_gram42_run56 : Option (Grid 12) := box5674_6_gram42_run56Rows.map Grid.ofRows
private theorem box5674_6_gram42_run56_eq : (box5674_6_gram42_run48.bind (run row5674Orientation.signs 8 0xb396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a3)) = box5674_6_gram42_run56 := by decide +kernel

private def box5674_6_gram42_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram42_run56.bind (run row5674Orientation.signs 8 0xb396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3))).map Grid.toRows)
private def box5674_6_gram42_run64 : Option (Grid 12) := box5674_6_gram42_run64Rows.map Grid.ofRows
private theorem box5674_6_gram42_run64_eq : (box5674_6_gram42_run56.bind (run row5674Orientation.signs 8 0xb396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3)) = box5674_6_gram42_run64 := by decide +kernel

private def box5674_6_gram42_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram42_run64.bind (run row5674Orientation.signs 8 0xb396a295a2b3b2a395a2ba52b932b396a295))).map Grid.toRows)
private def box5674_6_gram42_run72 : Option (Grid 12) := box5674_6_gram42_run72Rows.map Grid.ofRows
private theorem box5674_6_gram42_run72_eq : (box5674_6_gram42_run64.bind (run row5674Orientation.signs 8 0xb396a295a2b3b2a395a2ba52b932b396a295)) = box5674_6_gram42_run72 := by decide +kernel

private def box5674_6_gram42_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram42_run72.bind (run row5674Orientation.signs 1 0xb396))).map Grid.toRows)
private def box5674_6_gram42_run80 : Option (Grid 12) := box5674_6_gram42_run80Rows.map Grid.ofRows
private theorem box5674_6_gram42_run80_eq : (box5674_6_gram42_run72.bind (run row5674Orientation.signs 1 0xb396)) = box5674_6_gram42_run80 := by decide +kernel

private theorem box5674_6_gram42_run : box5674_6_gram41_left.bind (run row5674Orientation.signs 81 0xb396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a3ba9395a2b932b396a295a2b3b2a3ba9395a2b932a295a2b3b2a3ba93a29395b8a3978276769381929870) = box5674_6_gram42_run80 :=
  run_from_eq row5674Orientation.signs 8 73 0xb396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a3ba9395a2b932b396a295a2b3b2a3ba9395a2b932a295a2b3b2a3ba93a29395b8a3978276769381929870 box5674_6_gram42_run0_eq (run_from_eq row5674Orientation.signs 8 65 0xb396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a3ba9395a2b932b396a295a2b3b2a3ba9395a2b932a295a2b3b2a3 box5674_6_gram42_run8_eq (run_from_eq row5674Orientation.signs 8 57 0xb396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a3ba9395a2b932b396a295 box5674_6_gram42_run16_eq (run_from_eq row5674Orientation.signs 8 49 0xb396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396 box5674_6_gram42_run24_eq (run_from_eq row5674Orientation.signs 8 41 0xb396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932 box5674_6_gram42_run32_eq (run_from_eq row5674Orientation.signs 8 33 0xb396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52 box5674_6_gram42_run40_eq (run_from_eq row5674Orientation.signs 8 25 0xb396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2 box5674_6_gram42_run48_eq (run_from_eq row5674Orientation.signs 8 17 0xb396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a3 box5674_6_gram42_run56_eq (run_from_eq row5674Orientation.signs 8 9 0xb396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3 box5674_6_gram42_run64_eq (run_from_eq row5674Orientation.signs 8 1 0xb396a295a2b3b2a395a2ba52b932b396a295 box5674_6_gram42_run72_eq (box5674_6_gram42_run80_eq))))))))))

private def box5674_6_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram42_run80 0 0 1 9 (84797576450881) false).map Grid.toRows)
private def box5674_6_gram42_left : Option (Grid 12) := box5674_6_gram42_leftRows.map Grid.ofRows
private theorem box5674_6_gram42_left_eq : splitChild? row5674Orientation.signs box5674_6_gram42_run80 0 0 1 9 (84797576450881) false = box5674_6_gram42_left := by decide +kernel

private def box5674_6_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram42_run80 0 0 1 9 (84797576450881) true).map Grid.toRows)
private def box5674_6_gram42_right : Option (Grid 12) := box5674_6_gram42_rightRows.map Grid.ofRows
private theorem box5674_6_gram42_right_eq : splitChild? row5674Orientation.signs box5674_6_gram42_run80 0 0 1 9 (84797576450881) true = box5674_6_gram42_right := by decide +kernel

private def box5674_6_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram42_left.bind (run row5674Orientation.signs 8 0xb961b941b921b430b130213032bab396b2a592a5a295b184a2b340b3a3b295a2b062ba52b932b261b031b430a295b184a2b3b2a395a28192b162b062ba5282919870b430b396a295a2b3b2a3804395a28192b062ba52b9324391829140919031))).map Grid.toRows)
private def box5674_6_gram43_run0 : Option (Grid 12) := box5674_6_gram43_run0Rows.map Grid.ofRows
private theorem box5674_6_gram43_run0_eq : (box5674_6_gram42_left.bind (run row5674Orientation.signs 8 0xb961b941b921b430b130213032bab396b2a592a5a295b184a2b340b3a3b295a2b062ba52b932b261b031b430a295b184a2b3b2a395a28192b162b062ba5282919870b430b396a295a2b3b2a3804395a28192b062ba52b9324391829140919031)) = box5674_6_gram43_run0 := by decide +kernel

private def box5674_6_gram43_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram43_run0.bind (run row5674Orientation.signs 8 0xb961b941b921b430b130213032bab396b2a592a5a295b184a2b340b3a3b295a2b062ba52b932b261b031b430a295b184a2b3b2a395a28192b162b062ba5282919870b430b396a295a2b3b2a3804395a2))).map Grid.toRows)
private def box5674_6_gram43_run8 : Option (Grid 12) := box5674_6_gram43_run8Rows.map Grid.ofRows
private theorem box5674_6_gram43_run8_eq : (box5674_6_gram43_run0.bind (run row5674Orientation.signs 8 0xb961b941b921b430b130213032bab396b2a592a5a295b184a2b340b3a3b295a2b062ba52b932b261b031b430a295b184a2b3b2a395a28192b162b062ba5282919870b430b396a295a2b3b2a3804395a2)) = box5674_6_gram43_run8 := by decide +kernel

private def box5674_6_gram43_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram43_run8.bind (run row5674Orientation.signs 8 0xb961b941b921b430b130213032bab396b2a592a5a295b184a2b340b3a3b295a2b062ba52b932b261b031b430a295b184a2b3b2a395a28192b162b062ba528291))).map Grid.toRows)
private def box5674_6_gram43_run16 : Option (Grid 12) := box5674_6_gram43_run16Rows.map Grid.ofRows
private theorem box5674_6_gram43_run16_eq : (box5674_6_gram43_run8.bind (run row5674Orientation.signs 8 0xb961b941b921b430b130213032bab396b2a592a5a295b184a2b340b3a3b295a2b062ba52b932b261b031b430a295b184a2b3b2a395a28192b162b062ba528291)) = box5674_6_gram43_run16 := by decide +kernel

private def box5674_6_gram43_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram43_run16.bind (run row5674Orientation.signs 8 0xb961b941b921b430b130213032bab396b2a592a5a295b184a2b340b3a3b295a2b062ba52b932b261b031b430a295b184))).map Grid.toRows)
private def box5674_6_gram43_run24 : Option (Grid 12) := box5674_6_gram43_run24Rows.map Grid.ofRows
private theorem box5674_6_gram43_run24_eq : (box5674_6_gram43_run16.bind (run row5674Orientation.signs 8 0xb961b941b921b430b130213032bab396b2a592a5a295b184a2b340b3a3b295a2b062ba52b932b261b031b430a295b184)) = box5674_6_gram43_run24 := by decide +kernel

private def box5674_6_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram43_run24.bind (run row5674Orientation.signs 8 0xb961b941b921b430b130213032bab396b2a592a5a295b184a2b340b3a3b295a2))).map Grid.toRows)
private def box5674_6_gram43_run32 : Option (Grid 12) := box5674_6_gram43_run32Rows.map Grid.ofRows
private theorem box5674_6_gram43_run32_eq : (box5674_6_gram43_run24.bind (run row5674Orientation.signs 8 0xb961b941b921b430b130213032bab396b2a592a5a295b184a2b340b3a3b295a2)) = box5674_6_gram43_run32 := by decide +kernel

private def box5674_6_gram43_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram43_run32.bind (run row5674Orientation.signs 8 0xb961b941b921b430b130213032bab396))).map Grid.toRows)
private def box5674_6_gram43_run40 : Option (Grid 12) := box5674_6_gram43_run40Rows.map Grid.ofRows
private theorem box5674_6_gram43_run40_eq : (box5674_6_gram43_run32.bind (run row5674Orientation.signs 8 0xb961b941b921b430b130213032bab396)) = box5674_6_gram43_run40 := by decide +kernel

private theorem box5674_6_gram43_run : box5674_6_gram42_left.bind (run row5674Orientation.signs 48 0xb961b941b921b430b130213032bab396b2a592a5a295b184a2b340b3a3b295a2b062ba52b932b261b031b430a295b184a2b3b2a395a28192b162b062ba5282919870b430b396a295a2b3b2a3804395a28192b062ba52b9324391829140919031) = box5674_6_gram43_run40 :=
  run_from_eq row5674Orientation.signs 8 40 0xb961b941b921b430b130213032bab396b2a592a5a295b184a2b340b3a3b295a2b062ba52b932b261b031b430a295b184a2b3b2a395a28192b162b062ba5282919870b430b396a295a2b3b2a3804395a28192b062ba52b9324391829140919031 box5674_6_gram43_run0_eq (run_from_eq row5674Orientation.signs 8 32 0xb961b941b921b430b130213032bab396b2a592a5a295b184a2b340b3a3b295a2b062ba52b932b261b031b430a295b184a2b3b2a395a28192b162b062ba5282919870b430b396a295a2b3b2a3804395a2 box5674_6_gram43_run8_eq (run_from_eq row5674Orientation.signs 8 24 0xb961b941b921b430b130213032bab396b2a592a5a295b184a2b340b3a3b295a2b062ba52b932b261b031b430a295b184a2b3b2a395a28192b162b062ba528291 box5674_6_gram43_run16_eq (run_from_eq row5674Orientation.signs 8 16 0xb961b941b921b430b130213032bab396b2a592a5a295b184a2b340b3a3b295a2b062ba52b932b261b031b430a295b184 box5674_6_gram43_run24_eq (run_from_eq row5674Orientation.signs 8 8 0xb961b941b921b430b130213032bab396b2a592a5a295b184a2b340b3a3b295a2 box5674_6_gram43_run32_eq (box5674_6_gram43_run40_eq)))))

def box5674_6_gram43 : Tree 12 := .close 48 0xb961b941b921b430b130213032bab396b2a592a5a295b184a2b340b3a3b295a2b062ba52b932b261b031b430a295b184a2b3b2a395a28192b162b062ba5282919870b430b396a295a2b3b2a3804395a28192b062ba52b9324391829140919031
private theorem box5674_6_gram43_checked : box5674_6_gram43.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram42_left = true :=
  Tree.checkToFrom_close_eq box5674_6_gram43_run (by decide +kernel)

private def box5674_6_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram42_right.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_6_gram44_run0 : Option (Grid 12) := box5674_6_gram44_run0Rows.map Grid.ofRows
private theorem box5674_6_gram44_run0_eq : (box5674_6_gram42_right.bind (run row5674Orientation.signs 1 0x9031)) = box5674_6_gram44_run0 := by decide +kernel

private theorem box5674_6_gram44_run : box5674_6_gram42_right.bind (run row5674Orientation.signs 1 0x9031) = box5674_6_gram44_run0 :=
  box5674_6_gram44_run0_eq

def box5674_6_gram44 : Tree 12 := .close 1 0x9031
private theorem box5674_6_gram44_checked : box5674_6_gram44.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram42_right = true :=
  Tree.checkToFrom_close_eq box5674_6_gram44_run (by decide +kernel)

def box5674_6_gram42 : Tree 12 := .split 81 0xb396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a395a2ba52b932b396a295a2b3b2a3ba9395a2b932b396a295a2b3b2a3ba9395a2b932a295a2b3b2a3ba93a29395b8a3978276769381929870 1 9 (84797576450881) box5674_6_gram43 box5674_6_gram44
private theorem box5674_6_gram42_checked : box5674_6_gram42.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram41_left = true :=
  Tree.checkToFrom_split_eq box5674_6_gram42_run box5674_6_gram42_left_eq box5674_6_gram42_right_eq box5674_6_gram43_checked box5674_6_gram44_checked

private def box5674_6_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram41_right.bind (run row5674Orientation.signs 2 0xa293a397))).map Grid.toRows)
private def box5674_6_gram45_run0 : Option (Grid 12) := box5674_6_gram45_run0Rows.map Grid.ofRows
private theorem box5674_6_gram45_run0_eq : (box5674_6_gram41_right.bind (run row5674Orientation.signs 2 0xa293a397)) = box5674_6_gram45_run0 := by decide +kernel

private theorem box5674_6_gram45_run : box5674_6_gram41_right.bind (run row5674Orientation.signs 2 0xa293a397) = box5674_6_gram45_run0 :=
  box5674_6_gram45_run0_eq

private def box5674_6_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram45_run0 0 0 1 9 (80367368448296) false).map Grid.toRows)
private def box5674_6_gram45_left : Option (Grid 12) := box5674_6_gram45_leftRows.map Grid.ofRows
private theorem box5674_6_gram45_left_eq : splitChild? row5674Orientation.signs box5674_6_gram45_run0 0 0 1 9 (80367368448296) false = box5674_6_gram45_left := by decide +kernel

private def box5674_6_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram45_run0 0 0 1 9 (80367368448296) true).map Grid.toRows)
private def box5674_6_gram45_right : Option (Grid 12) := box5674_6_gram45_rightRows.map Grid.ofRows
private theorem box5674_6_gram45_right_eq : splitChild? row5674Orientation.signs box5674_6_gram45_run0 0 0 1 9 (80367368448296) true = box5674_6_gram45_right := by decide +kernel

private def box5674_6_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram45_left.bind (run row5674Orientation.signs 7 0xa1b3b162b2a3a295ba9395a29031))).map Grid.toRows)
private def box5674_6_gram46_run0 : Option (Grid 12) := box5674_6_gram46_run0Rows.map Grid.ofRows
private theorem box5674_6_gram46_run0_eq : (box5674_6_gram45_left.bind (run row5674Orientation.signs 7 0xa1b3b162b2a3a295ba9395a29031)) = box5674_6_gram46_run0 := by decide +kernel

private theorem box5674_6_gram46_run : box5674_6_gram45_left.bind (run row5674Orientation.signs 7 0xa1b3b162b2a3a295ba9395a29031) = box5674_6_gram46_run0 :=
  box5674_6_gram46_run0_eq

private def box5674_6_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram46_run0 0 0 3 9 (-142714689949524) false).map Grid.toRows)
private def box5674_6_gram46_left : Option (Grid 12) := box5674_6_gram46_leftRows.map Grid.ofRows
private theorem box5674_6_gram46_left_eq : splitChild? row5674Orientation.signs box5674_6_gram46_run0 0 0 3 9 (-142714689949524) false = box5674_6_gram46_left := by decide +kernel

private def box5674_6_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_6_gram46_run0 0 0 3 9 (-142714689949524) true).map Grid.toRows)
private def box5674_6_gram46_right : Option (Grid 12) := box5674_6_gram46_rightRows.map Grid.ofRows
private theorem box5674_6_gram46_right_eq : splitChild? row5674Orientation.signs box5674_6_gram46_run0 0 0 3 9 (-142714689949524) true = box5674_6_gram46_right := by decide +kernel

private def box5674_6_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram46_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_6_gram47_run0 : Option (Grid 12) := box5674_6_gram47_run0Rows.map Grid.ofRows
private theorem box5674_6_gram47_run0_eq : (box5674_6_gram46_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_6_gram47_run0 := by decide +kernel

private theorem box5674_6_gram47_run : box5674_6_gram46_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_6_gram47_run0 :=
  box5674_6_gram47_run0_eq

def box5674_6_gram47 : Tree 12 := .close 1 0x9031
private theorem box5674_6_gram47_checked : box5674_6_gram47.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram46_left = true :=
  Tree.checkToFrom_close_eq box5674_6_gram47_run (by decide +kernel)

private def box5674_6_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram46_right.bind (run row5674Orientation.signs 8 0x72a5a2b37293ba32759032103297b39672a5a295a2b3b2a3ba93729395a25062b9326032a291759021303210b396a295a1b3b2a3ba93a19395a2b16250626032a2912130a3973296b293a1939063b932))).map Grid.toRows)
private def box5674_6_gram48_run0 : Option (Grid 12) := box5674_6_gram48_run0Rows.map Grid.ofRows
private theorem box5674_6_gram48_run0_eq : (box5674_6_gram46_right.bind (run row5674Orientation.signs 8 0x72a5a2b37293ba32759032103297b39672a5a295a2b3b2a3ba93729395a25062b9326032a291759021303210b396a295a1b3b2a3ba93a19395a2b16250626032a2912130a3973296b293a1939063b932)) = box5674_6_gram48_run0 := by decide +kernel

private def box5674_6_gram48_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram48_run0.bind (run row5674Orientation.signs 8 0x72a5a2b37293ba32759032103297b39672a5a295a2b3b2a3ba93729395a25062b9326032a291759021303210b396a295a1b3b2a3ba93a19395a2b16250626032))).map Grid.toRows)
private def box5674_6_gram48_run8 : Option (Grid 12) := box5674_6_gram48_run8Rows.map Grid.ofRows
private theorem box5674_6_gram48_run8_eq : (box5674_6_gram48_run0.bind (run row5674Orientation.signs 8 0x72a5a2b37293ba32759032103297b39672a5a295a2b3b2a3ba93729395a25062b9326032a291759021303210b396a295a1b3b2a3ba93a19395a2b16250626032)) = box5674_6_gram48_run8 := by decide +kernel

private def box5674_6_gram48_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram48_run8.bind (run row5674Orientation.signs 8 0x72a5a2b37293ba32759032103297b39672a5a295a2b3b2a3ba93729395a25062b9326032a291759021303210b396a295))).map Grid.toRows)
private def box5674_6_gram48_run16 : Option (Grid 12) := box5674_6_gram48_run16Rows.map Grid.ofRows
private theorem box5674_6_gram48_run16_eq : (box5674_6_gram48_run8.bind (run row5674Orientation.signs 8 0x72a5a2b37293ba32759032103297b39672a5a295a2b3b2a3ba93729395a25062b9326032a291759021303210b396a295)) = box5674_6_gram48_run16 := by decide +kernel

private def box5674_6_gram48_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram48_run16.bind (run row5674Orientation.signs 8 0x72a5a2b37293ba32759032103297b39672a5a295a2b3b2a3ba93729395a25062))).map Grid.toRows)
private def box5674_6_gram48_run24 : Option (Grid 12) := box5674_6_gram48_run24Rows.map Grid.ofRows
private theorem box5674_6_gram48_run24_eq : (box5674_6_gram48_run16.bind (run row5674Orientation.signs 8 0x72a5a2b37293ba32759032103297b39672a5a295a2b3b2a3ba93729395a25062)) = box5674_6_gram48_run24 := by decide +kernel

private def box5674_6_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram48_run24.bind (run row5674Orientation.signs 8 0x72a5a2b37293ba32759032103297b396))).map Grid.toRows)
private def box5674_6_gram48_run32 : Option (Grid 12) := box5674_6_gram48_run32Rows.map Grid.ofRows
private theorem box5674_6_gram48_run32_eq : (box5674_6_gram48_run24.bind (run row5674Orientation.signs 8 0x72a5a2b37293ba32759032103297b396)) = box5674_6_gram48_run32 := by decide +kernel

private theorem box5674_6_gram48_run : box5674_6_gram46_right.bind (run row5674Orientation.signs 40 0x72a5a2b37293ba32759032103297b39672a5a295a2b3b2a3ba93729395a25062b9326032a291759021303210b396a295a1b3b2a3ba93a19395a2b16250626032a2912130a3973296b293a1939063b932) = box5674_6_gram48_run32 :=
  run_from_eq row5674Orientation.signs 8 32 0x72a5a2b37293ba32759032103297b39672a5a295a2b3b2a3ba93729395a25062b9326032a291759021303210b396a295a1b3b2a3ba93a19395a2b16250626032a2912130a3973296b293a1939063b932 box5674_6_gram48_run0_eq (run_from_eq row5674Orientation.signs 8 24 0x72a5a2b37293ba32759032103297b39672a5a295a2b3b2a3ba93729395a25062b9326032a291759021303210b396a295a1b3b2a3ba93a19395a2b16250626032 box5674_6_gram48_run8_eq (run_from_eq row5674Orientation.signs 8 16 0x72a5a2b37293ba32759032103297b39672a5a295a2b3b2a3ba93729395a25062b9326032a291759021303210b396a295 box5674_6_gram48_run16_eq (run_from_eq row5674Orientation.signs 8 8 0x72a5a2b37293ba32759032103297b39672a5a295a2b3b2a3ba93729395a25062 box5674_6_gram48_run24_eq (box5674_6_gram48_run32_eq))))

def box5674_6_gram48 : Tree 12 := .close 40 0x72a5a2b37293ba32759032103297b39672a5a295a2b3b2a3ba93729395a25062b9326032a291759021303210b396a295a1b3b2a3ba93a19395a2b16250626032a2912130a3973296b293a1939063b932
private theorem box5674_6_gram48_checked : box5674_6_gram48.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram46_right = true :=
  Tree.checkToFrom_close_eq box5674_6_gram48_run (by decide +kernel)

def box5674_6_gram46 : Tree 12 := .split 7 0xa1b3b162b2a3a295ba9395a29031 3 9 (-142714689949524) box5674_6_gram47 box5674_6_gram48
private theorem box5674_6_gram46_checked : box5674_6_gram46.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram45_left = true :=
  Tree.checkToFrom_split_eq box5674_6_gram46_run box5674_6_gram46_left_eq box5674_6_gram46_right_eq box5674_6_gram47_checked box5674_6_gram48_checked

private def box5674_6_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_6_gram45_right.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_6_gram49_run0 : Option (Grid 12) := box5674_6_gram49_run0Rows.map Grid.ofRows
private theorem box5674_6_gram49_run0_eq : (box5674_6_gram45_right.bind (run row5674Orientation.signs 1 0x9031)) = box5674_6_gram49_run0 := by decide +kernel

private theorem box5674_6_gram49_run : box5674_6_gram45_right.bind (run row5674Orientation.signs 1 0x9031) = box5674_6_gram49_run0 :=
  box5674_6_gram49_run0_eq

def box5674_6_gram49 : Tree 12 := .close 1 0x9031
private theorem box5674_6_gram49_checked : box5674_6_gram49.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram45_right = true :=
  Tree.checkToFrom_close_eq box5674_6_gram49_run (by decide +kernel)

def box5674_6_gram45 : Tree 12 := .split 2 0xa293a397 1 9 (80367368448296) box5674_6_gram46 box5674_6_gram49
private theorem box5674_6_gram45_checked : box5674_6_gram45.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram41_right = true :=
  Tree.checkToFrom_split_eq box5674_6_gram45_run box5674_6_gram45_left_eq box5674_6_gram45_right_eq box5674_6_gram46_checked box5674_6_gram49_checked

def box5674_6_gram41 : Tree 12 := .split 8 0x8041b396b93240918276b29372939063 7 9 (-136507749586644) box5674_6_gram42 box5674_6_gram45
private theorem box5674_6_gram41_checked : box5674_6_gram41.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram39_right = true :=
  Tree.checkToFrom_split_eq box5674_6_gram41_run box5674_6_gram41_left_eq box5674_6_gram41_right_eq box5674_6_gram42_checked box5674_6_gram45_checked

def box5674_6_gram39 : Tree 12 := .split 0 0x0 3 9 (-157686829824198) box5674_6_gram40 box5674_6_gram41
private theorem box5674_6_gram39_checked : box5674_6_gram39.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram17_right = true :=
  Tree.checkToFrom_split_eq box5674_6_gram39_run box5674_6_gram39_left_eq box5674_6_gram39_right_eq box5674_6_gram40_checked box5674_6_gram41_checked

def box5674_6_gram17 : Tree 12 := .split 0 0x0 1 9 (63219753662580) box5674_6_gram18 box5674_6_gram39
theorem box5674_6_gram17_checked : box5674_6_gram17.checkToFrom row5674Orientation.signs (fun _ => false) box5674_6_gram3_right = true :=
  Tree.checkToFrom_split_eq box5674_6_gram17_run box5674_6_gram17_left_eq box5674_6_gram17_right_eq box5674_6_gram18_checked box5674_6_gram39_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
