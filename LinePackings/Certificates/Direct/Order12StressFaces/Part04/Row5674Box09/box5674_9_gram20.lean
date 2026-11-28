module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box09.Bounds

/-! # Gram checks for row 5674 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box5674_9_gram20_run : box5674_9_gram19_left.bind (run row5674Orientation.signs 0 0x0) = box5674_9_gram19_left :=
  run_from_zero row5674Orientation.signs 0 box5674_9_gram19_left

private def box5674_9_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram19_left 0 0 3 9 (-168056585588213) false).map Grid.toRows)
private def box5674_9_gram20_left : Option (Grid 12) := box5674_9_gram20_leftRows.map Grid.ofRows
private theorem box5674_9_gram20_left_eq : splitChild? row5674Orientation.signs box5674_9_gram19_left 0 0 3 9 (-168056585588213) false = box5674_9_gram20_left := by decide +kernel

private def box5674_9_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram19_left 0 0 3 9 (-168056585588213) true).map Grid.toRows)
private def box5674_9_gram20_right : Option (Grid 12) := box5674_9_gram20_rightRows.map Grid.ofRows
private theorem box5674_9_gram20_right_eq : splitChild? row5674Orientation.signs box5674_9_gram19_left 0 0 3 9 (-168056585588213) true = box5674_9_gram20_right := by decide +kernel

private def box5674_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram20_left.bind (run row5674Orientation.signs 8 0x4230429043914291403191737163a0634391a697a3977693409391739063714380434391))).map Grid.toRows)
private def box5674_9_gram21_run0 : Option (Grid 12) := box5674_9_gram21_run0Rows.map Grid.ofRows
private theorem box5674_9_gram21_run0_eq : (box5674_9_gram20_left.bind (run row5674Orientation.signs 8 0x4230429043914291403191737163a0634391a697a3977693409391739063714380434391)) = box5674_9_gram21_run0 := by decide +kernel

private def box5674_9_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram21_run0.bind (run row5674Orientation.signs 8 0x4230429043914291403191737163a0634391a697))).map Grid.toRows)
private def box5674_9_gram21_run8 : Option (Grid 12) := box5674_9_gram21_run8Rows.map Grid.ofRows
private theorem box5674_9_gram21_run8_eq : (box5674_9_gram21_run0.bind (run row5674Orientation.signs 8 0x4230429043914291403191737163a0634391a697)) = box5674_9_gram21_run8 := by decide +kernel

private def box5674_9_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram21_run8.bind (run row5674Orientation.signs 2 0x42304290))).map Grid.toRows)
private def box5674_9_gram21_run16 : Option (Grid 12) := box5674_9_gram21_run16Rows.map Grid.ofRows
private theorem box5674_9_gram21_run16_eq : (box5674_9_gram21_run8.bind (run row5674Orientation.signs 2 0x42304290)) = box5674_9_gram21_run16 := by decide +kernel

private theorem box5674_9_gram21_run : box5674_9_gram20_left.bind (run row5674Orientation.signs 18 0x4230429043914291403191737163a0634391a697a3977693409391739063714380434391) = box5674_9_gram21_run16 :=
  run_from_eq row5674Orientation.signs 8 10 0x4230429043914291403191737163a0634391a697a3977693409391739063714380434391 box5674_9_gram21_run0_eq (run_from_eq row5674Orientation.signs 8 2 0x4230429043914291403191737163a0634391a697 box5674_9_gram21_run8_eq (box5674_9_gram21_run16_eq))

private def box5674_9_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram21_run16 0 0 7 9 (-138420428953119) false).map Grid.toRows)
private def box5674_9_gram21_left : Option (Grid 12) := box5674_9_gram21_leftRows.map Grid.ofRows
private theorem box5674_9_gram21_left_eq : splitChild? row5674Orientation.signs box5674_9_gram21_run16 0 0 7 9 (-138420428953119) false = box5674_9_gram21_left := by decide +kernel

private def box5674_9_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram21_run16 0 0 7 9 (-138420428953119) true).map Grid.toRows)
private def box5674_9_gram21_right : Option (Grid 12) := box5674_9_gram21_rightRows.map Grid.ofRows
private theorem box5674_9_gram21_right_eq : splitChild? row5674Orientation.signs box5674_9_gram21_run16 0 0 7 9 (-138420428953119) true = box5674_9_gram21_right := by decide +kernel

private def box5674_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram21_left.bind (run row5674Orientation.signs 8 0xb184b432b291b184b932b43281949870804181949870))).map Grid.toRows)
private def box5674_9_gram22_run0 : Option (Grid 12) := box5674_9_gram22_run0Rows.map Grid.ofRows
private theorem box5674_9_gram22_run0_eq : (box5674_9_gram21_left.bind (run row5674Orientation.signs 8 0xb184b432b291b184b932b43281949870804181949870)) = box5674_9_gram22_run0 := by decide +kernel

private def box5674_9_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram22_run0.bind (run row5674Orientation.signs 3 0xb184b432b291))).map Grid.toRows)
private def box5674_9_gram22_run8 : Option (Grid 12) := box5674_9_gram22_run8Rows.map Grid.ofRows
private theorem box5674_9_gram22_run8_eq : (box5674_9_gram22_run0.bind (run row5674Orientation.signs 3 0xb184b432b291)) = box5674_9_gram22_run8 := by decide +kernel

private theorem box5674_9_gram22_run : box5674_9_gram21_left.bind (run row5674Orientation.signs 11 0xb184b432b291b184b932b43281949870804181949870) = box5674_9_gram22_run8 :=
  run_from_eq row5674Orientation.signs 8 3 0xb184b432b291b184b932b43281949870804181949870 box5674_9_gram22_run0_eq (box5674_9_gram22_run8_eq)

private def box5674_9_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram22_run8 0 0 3 9 (-187769413898027) false).map Grid.toRows)
private def box5674_9_gram22_left : Option (Grid 12) := box5674_9_gram22_leftRows.map Grid.ofRows
private theorem box5674_9_gram22_left_eq : splitChild? row5674Orientation.signs box5674_9_gram22_run8 0 0 3 9 (-187769413898027) false = box5674_9_gram22_left := by decide +kernel

private def box5674_9_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram22_run8 0 0 3 9 (-187769413898027) true).map Grid.toRows)
private def box5674_9_gram22_right : Option (Grid 12) := box5674_9_gram22_rightRows.map Grid.ofRows
private theorem box5674_9_gram22_right_eq : splitChild? row5674Orientation.signs box5674_9_gram22_run8 0 0 3 9 (-187769413898027) true = box5674_9_gram22_right := by decide +kernel

private def box5674_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram22_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_9_gram23_run0 : Option (Grid 12) := box5674_9_gram23_run0Rows.map Grid.ofRows
private theorem box5674_9_gram23_run0_eq : (box5674_9_gram22_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_9_gram23_run0 := by decide +kernel

private theorem box5674_9_gram23_run : box5674_9_gram22_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_9_gram23_run0 :=
  box5674_9_gram23_run0_eq

def box5674_9_gram23 : Tree 12 := .close 1 0x9031
private theorem box5674_9_gram23_checked : box5674_9_gram23.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram22_left = true :=
  Tree.checkToFrom_close_eq box5674_9_gram23_run (by decide +kernel)

private def box5674_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram22_right.bind (run row5674Orientation.signs 8 0x92a5a29192619521219051a9a17651b3a19391737163b162b29192612190a697a397769390639043b932))).map Grid.toRows)
private def box5674_9_gram24_run0 : Option (Grid 12) := box5674_9_gram24_run0Rows.map Grid.ofRows
private theorem box5674_9_gram24_run0_eq : (box5674_9_gram22_right.bind (run row5674Orientation.signs 8 0x92a5a29192619521219051a9a17651b3a19391737163b162b29192612190a697a397769390639043b932)) = box5674_9_gram24_run0 := by decide +kernel

private def box5674_9_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram24_run0.bind (run row5674Orientation.signs 8 0x92a5a29192619521219051a9a17651b3a19391737163b162b291))).map Grid.toRows)
private def box5674_9_gram24_run8 : Option (Grid 12) := box5674_9_gram24_run8Rows.map Grid.ofRows
private theorem box5674_9_gram24_run8_eq : (box5674_9_gram24_run0.bind (run row5674Orientation.signs 8 0x92a5a29192619521219051a9a17651b3a19391737163b162b291)) = box5674_9_gram24_run8 := by decide +kernel

private def box5674_9_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram24_run8.bind (run row5674Orientation.signs 5 0x92a5a291926195212190))).map Grid.toRows)
private def box5674_9_gram24_run16 : Option (Grid 12) := box5674_9_gram24_run16Rows.map Grid.ofRows
private theorem box5674_9_gram24_run16_eq : (box5674_9_gram24_run8.bind (run row5674Orientation.signs 5 0x92a5a291926195212190)) = box5674_9_gram24_run16 := by decide +kernel

private theorem box5674_9_gram24_run : box5674_9_gram22_right.bind (run row5674Orientation.signs 21 0x92a5a29192619521219051a9a17651b3a19391737163b162b29192612190a697a397769390639043b932) = box5674_9_gram24_run16 :=
  run_from_eq row5674Orientation.signs 8 13 0x92a5a29192619521219051a9a17651b3a19391737163b162b29192612190a697a397769390639043b932 box5674_9_gram24_run0_eq (run_from_eq row5674Orientation.signs 8 5 0x92a5a29192619521219051a9a17651b3a19391737163b162b291 box5674_9_gram24_run8_eq (box5674_9_gram24_run16_eq))

def box5674_9_gram24 : Tree 12 := .close 21 0x92a5a29192619521219051a9a17651b3a19391737163b162b29192612190a697a397769390639043b932
private theorem box5674_9_gram24_checked : box5674_9_gram24.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram22_right = true :=
  Tree.checkToFrom_close_eq box5674_9_gram24_run (by decide +kernel)

def box5674_9_gram22 : Tree 12 := .split 11 0xb184b432b291b184b932b43281949870804181949870 3 9 (-187769413898027) box5674_9_gram23 box5674_9_gram24
private theorem box5674_9_gram22_checked : box5674_9_gram22.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram21_left = true :=
  Tree.checkToFrom_split_eq box5674_9_gram22_run box5674_9_gram22_left_eq box5674_9_gram22_right_eq box5674_9_gram23_checked box5674_9_gram24_checked

private def box5674_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram21_right.bind (run row5674Orientation.signs 8 0xa295a1b3b1624031b24342919261a697a39776939173))).map Grid.toRows)
private def box5674_9_gram25_run0 : Option (Grid 12) := box5674_9_gram25_run0Rows.map Grid.ofRows
private theorem box5674_9_gram25_run0_eq : (box5674_9_gram21_right.bind (run row5674Orientation.signs 8 0xa295a1b3b1624031b24342919261a697a39776939173)) = box5674_9_gram25_run0 := by decide +kernel

private def box5674_9_gram25_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram25_run0.bind (run row5674Orientation.signs 3 0xa295a1b3b162))).map Grid.toRows)
private def box5674_9_gram25_run8 : Option (Grid 12) := box5674_9_gram25_run8Rows.map Grid.ofRows
private theorem box5674_9_gram25_run8_eq : (box5674_9_gram25_run0.bind (run row5674Orientation.signs 3 0xa295a1b3b162)) = box5674_9_gram25_run8 := by decide +kernel

private theorem box5674_9_gram25_run : box5674_9_gram21_right.bind (run row5674Orientation.signs 11 0xa295a1b3b1624031b24342919261a697a39776939173) = box5674_9_gram25_run8 :=
  run_from_eq row5674Orientation.signs 8 3 0xa295a1b3b1624031b24342919261a697a39776939173 box5674_9_gram25_run0_eq (box5674_9_gram25_run8_eq)

private def box5674_9_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram25_run8 0 0 3 9 (-187769413898027) false).map Grid.toRows)
private def box5674_9_gram25_left : Option (Grid 12) := box5674_9_gram25_leftRows.map Grid.ofRows
private theorem box5674_9_gram25_left_eq : splitChild? row5674Orientation.signs box5674_9_gram25_run8 0 0 3 9 (-187769413898027) false = box5674_9_gram25_left := by decide +kernel

private def box5674_9_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram25_run8 0 0 3 9 (-187769413898027) true).map Grid.toRows)
private def box5674_9_gram25_right : Option (Grid 12) := box5674_9_gram25_rightRows.map Grid.ofRows
private theorem box5674_9_gram25_right_eq : splitChild? row5674Orientation.signs box5674_9_gram25_run8 0 0 3 9 (-187769413898027) true = box5674_9_gram25_right := by decide +kernel

private def box5674_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram25_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_9_gram26_run0 : Option (Grid 12) := box5674_9_gram26_run0Rows.map Grid.ofRows
private theorem box5674_9_gram26_run0_eq : (box5674_9_gram25_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_9_gram26_run0 := by decide +kernel

private theorem box5674_9_gram26_run : box5674_9_gram25_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_9_gram26_run0 :=
  box5674_9_gram26_run0_eq

def box5674_9_gram26 : Tree 12 := .close 1 0x9031
private theorem box5674_9_gram26_checked : box5674_9_gram26.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram25_left = true :=
  Tree.checkToFrom_close_eq box5674_9_gram26_run (by decide +kernel)

private def box5674_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram25_right.bind (run row5674Orientation.signs 8 0x72a5a29595a2a29175907290a295a193a1737163904395a250a2a0924391a29192612190a397a097a1767693a193917390639043))).map Grid.toRows)
private def box5674_9_gram27_run0 : Option (Grid 12) := box5674_9_gram27_run0Rows.map Grid.ofRows
private theorem box5674_9_gram27_run0_eq : (box5674_9_gram25_right.bind (run row5674Orientation.signs 8 0x72a5a29595a2a29175907290a295a193a1737163904395a250a2a0924391a29192612190a397a097a1767693a193917390639043)) = box5674_9_gram27_run0 := by decide +kernel

private def box5674_9_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram27_run0.bind (run row5674Orientation.signs 8 0x72a5a29595a2a29175907290a295a193a1737163904395a250a2a0924391a29192612190))).map Grid.toRows)
private def box5674_9_gram27_run8 : Option (Grid 12) := box5674_9_gram27_run8Rows.map Grid.ofRows
private theorem box5674_9_gram27_run8_eq : (box5674_9_gram27_run0.bind (run row5674Orientation.signs 8 0x72a5a29595a2a29175907290a295a193a1737163904395a250a2a0924391a29192612190)) = box5674_9_gram27_run8 := by decide +kernel

private def box5674_9_gram27_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram27_run8.bind (run row5674Orientation.signs 8 0x72a5a29595a2a29175907290a295a193a1737163))).map Grid.toRows)
private def box5674_9_gram27_run16 : Option (Grid 12) := box5674_9_gram27_run16Rows.map Grid.ofRows
private theorem box5674_9_gram27_run16_eq : (box5674_9_gram27_run8.bind (run row5674Orientation.signs 8 0x72a5a29595a2a29175907290a295a193a1737163)) = box5674_9_gram27_run16 := by decide +kernel

private def box5674_9_gram27_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram27_run16.bind (run row5674Orientation.signs 2 0x72a5a295))).map Grid.toRows)
private def box5674_9_gram27_run24 : Option (Grid 12) := box5674_9_gram27_run24Rows.map Grid.ofRows
private theorem box5674_9_gram27_run24_eq : (box5674_9_gram27_run16.bind (run row5674Orientation.signs 2 0x72a5a295)) = box5674_9_gram27_run24 := by decide +kernel

private theorem box5674_9_gram27_run : box5674_9_gram25_right.bind (run row5674Orientation.signs 26 0x72a5a29595a2a29175907290a295a193a1737163904395a250a2a0924391a29192612190a397a097a1767693a193917390639043) = box5674_9_gram27_run24 :=
  run_from_eq row5674Orientation.signs 8 18 0x72a5a29595a2a29175907290a295a193a1737163904395a250a2a0924391a29192612190a397a097a1767693a193917390639043 box5674_9_gram27_run0_eq (run_from_eq row5674Orientation.signs 8 10 0x72a5a29595a2a29175907290a295a193a1737163904395a250a2a0924391a29192612190 box5674_9_gram27_run8_eq (run_from_eq row5674Orientation.signs 8 2 0x72a5a29595a2a29175907290a295a193a1737163 box5674_9_gram27_run16_eq (box5674_9_gram27_run24_eq)))

def box5674_9_gram27 : Tree 12 := .close 26 0x72a5a29595a2a29175907290a295a193a1737163904395a250a2a0924391a29192612190a397a097a1767693a193917390639043
private theorem box5674_9_gram27_checked : box5674_9_gram27.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram25_right = true :=
  Tree.checkToFrom_close_eq box5674_9_gram27_run (by decide +kernel)

def box5674_9_gram25 : Tree 12 := .split 11 0xa295a1b3b1624031b24342919261a697a39776939173 3 9 (-187769413898027) box5674_9_gram26 box5674_9_gram27
private theorem box5674_9_gram25_checked : box5674_9_gram25.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram21_right = true :=
  Tree.checkToFrom_split_eq box5674_9_gram25_run box5674_9_gram25_left_eq box5674_9_gram25_right_eq box5674_9_gram26_checked box5674_9_gram27_checked

def box5674_9_gram21 : Tree 12 := .split 18 0x4230429043914291403191737163a0634391a697a3977693409391739063714380434391 7 9 (-138420428953119) box5674_9_gram22 box5674_9_gram25
private theorem box5674_9_gram21_checked : box5674_9_gram21.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram20_left = true :=
  Tree.checkToFrom_split_eq box5674_9_gram21_run box5674_9_gram21_left_eq box5674_9_gram21_right_eq box5674_9_gram22_checked box5674_9_gram25_checked

private def box5674_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram20_right.bind (run row5674Orientation.signs 4 0xb396b932b2939063))).map Grid.toRows)
private def box5674_9_gram28_run0 : Option (Grid 12) := box5674_9_gram28_run0Rows.map Grid.ofRows
private theorem box5674_9_gram28_run0_eq : (box5674_9_gram20_right.bind (run row5674Orientation.signs 4 0xb396b932b2939063)) = box5674_9_gram28_run0 := by decide +kernel

private theorem box5674_9_gram28_run : box5674_9_gram20_right.bind (run row5674Orientation.signs 4 0xb396b932b2939063) = box5674_9_gram28_run0 :=
  box5674_9_gram28_run0_eq

private def box5674_9_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram28_run0 0 0 7 9 (-138420428953119) false).map Grid.toRows)
private def box5674_9_gram28_left : Option (Grid 12) := box5674_9_gram28_leftRows.map Grid.ofRows
private theorem box5674_9_gram28_left_eq : splitChild? row5674Orientation.signs box5674_9_gram28_run0 0 0 7 9 (-138420428953119) false = box5674_9_gram28_left := by decide +kernel

private def box5674_9_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram28_run0 0 0 7 9 (-138420428953119) true).map Grid.toRows)
private def box5674_9_gram28_right : Option (Grid 12) := box5674_9_gram28_rightRows.map Grid.ofRows
private theorem box5674_9_gram28_right_eq : splitChild? row5674Orientation.signs box5674_9_gram28_run0 0 0 7 9 (-138420428953119) true = box5674_9_gram28_right := by decide +kernel

private def box5674_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram28_left.bind (run row5674Orientation.signs 5 0xa1b3a063b162a697a397))).map Grid.toRows)
private def box5674_9_gram29_run0 : Option (Grid 12) := box5674_9_gram29_run0Rows.map Grid.ofRows
private theorem box5674_9_gram29_run0_eq : (box5674_9_gram28_left.bind (run row5674Orientation.signs 5 0xa1b3a063b162a697a397)) = box5674_9_gram29_run0 := by decide +kernel

private theorem box5674_9_gram29_run : box5674_9_gram28_left.bind (run row5674Orientation.signs 5 0xa1b3a063b162a697a397) = box5674_9_gram29_run0 :=
  box5674_9_gram29_run0_eq

private def box5674_9_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram29_run0 0 0 1 9 (44353861350717) false).map Grid.toRows)
private def box5674_9_gram29_left : Option (Grid 12) := box5674_9_gram29_leftRows.map Grid.ofRows
private theorem box5674_9_gram29_left_eq : splitChild? row5674Orientation.signs box5674_9_gram29_run0 0 0 1 9 (44353861350717) false = box5674_9_gram29_left := by decide +kernel

private def box5674_9_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram29_run0 0 0 1 9 (44353861350717) true).map Grid.toRows)
private def box5674_9_gram29_right : Option (Grid 12) := box5674_9_gram29_rightRows.map Grid.ofRows
private theorem box5674_9_gram29_right_eq : splitChild? row5674Orientation.signs box5674_9_gram29_run0 0 0 1 9 (44353861350717) true = box5674_9_gram29_right := by decide +kernel

private def box5674_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram29_left.bind (run row5674Orientation.signs 8 0x95b8987080918194987080918194987080418031403181947194b9324391409192619870))).map Grid.toRows)
private def box5674_9_gram30_run0 : Option (Grid 12) := box5674_9_gram30_run0Rows.map Grid.ofRows
private theorem box5674_9_gram30_run0_eq : (box5674_9_gram29_left.bind (run row5674Orientation.signs 8 0x95b8987080918194987080918194987080418031403181947194b9324391409192619870)) = box5674_9_gram30_run0 := by decide +kernel

private def box5674_9_gram30_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram30_run0.bind (run row5674Orientation.signs 8 0x95b8987080918194987080918194987080418031))).map Grid.toRows)
private def box5674_9_gram30_run8 : Option (Grid 12) := box5674_9_gram30_run8Rows.map Grid.ofRows
private theorem box5674_9_gram30_run8_eq : (box5674_9_gram30_run0.bind (run row5674Orientation.signs 8 0x95b8987080918194987080918194987080418031)) = box5674_9_gram30_run8 := by decide +kernel

private def box5674_9_gram30_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram30_run8.bind (run row5674Orientation.signs 2 0x95b89870))).map Grid.toRows)
private def box5674_9_gram30_run16 : Option (Grid 12) := box5674_9_gram30_run16Rows.map Grid.ofRows
private theorem box5674_9_gram30_run16_eq : (box5674_9_gram30_run8.bind (run row5674Orientation.signs 2 0x95b89870)) = box5674_9_gram30_run16 := by decide +kernel

private theorem box5674_9_gram30_run : box5674_9_gram29_left.bind (run row5674Orientation.signs 18 0x95b8987080918194987080918194987080418031403181947194b9324391409192619870) = box5674_9_gram30_run16 :=
  run_from_eq row5674Orientation.signs 8 10 0x95b8987080918194987080918194987080418031403181947194b9324391409192619870 box5674_9_gram30_run0_eq (run_from_eq row5674Orientation.signs 8 2 0x95b8987080918194987080918194987080418031 box5674_9_gram30_run8_eq (box5674_9_gram30_run16_eq))

private def box5674_9_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram30_run16 0 0 3 9 (-148343757278399) false).map Grid.toRows)
private def box5674_9_gram30_left : Option (Grid 12) := box5674_9_gram30_leftRows.map Grid.ofRows
private theorem box5674_9_gram30_left_eq : splitChild? row5674Orientation.signs box5674_9_gram30_run16 0 0 3 9 (-148343757278399) false = box5674_9_gram30_left := by decide +kernel

private def box5674_9_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram30_run16 0 0 3 9 (-148343757278399) true).map Grid.toRows)
private def box5674_9_gram30_right : Option (Grid 12) := box5674_9_gram30_rightRows.map Grid.ofRows
private theorem box5674_9_gram30_right_eq : splitChild? row5674Orientation.signs box5674_9_gram30_run16 0 0 3 9 (-148343757278399) true = box5674_9_gram30_right := by decide +kernel

private def box5674_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram30_left.bind (run row5674Orientation.signs 8 0x632121306120321021b6b18432612190b430b0a6b396b2a3ba939063b062b93260329261326121903210a097b2a3ba93a6939063b9326032a29140919261326140312190a397b396a176a295a6937693b293a19390634391))).map Grid.toRows)
private def box5674_9_gram31_run0 : Option (Grid 12) := box5674_9_gram31_run0Rows.map Grid.ofRows
private theorem box5674_9_gram31_run0_eq : (box5674_9_gram30_left.bind (run row5674Orientation.signs 8 0x632121306120321021b6b18432612190b430b0a6b396b2a3ba939063b062b93260329261326121903210a097b2a3ba93a6939063b9326032a29140919261326140312190a397b396a176a295a6937693b293a19390634391)) = box5674_9_gram31_run0 := by decide +kernel

private def box5674_9_gram31_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram31_run0.bind (run row5674Orientation.signs 8 0x632121306120321021b6b18432612190b430b0a6b396b2a3ba939063b062b93260329261326121903210a097b2a3ba93a6939063b9326032a29140919261326140312190a397b396))).map Grid.toRows)
private def box5674_9_gram31_run8 : Option (Grid 12) := box5674_9_gram31_run8Rows.map Grid.ofRows
private theorem box5674_9_gram31_run8_eq : (box5674_9_gram31_run0.bind (run row5674Orientation.signs 8 0x632121306120321021b6b18432612190b430b0a6b396b2a3ba939063b062b93260329261326121903210a097b2a3ba93a6939063b9326032a29140919261326140312190a397b396)) = box5674_9_gram31_run8 := by decide +kernel

private def box5674_9_gram31_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram31_run8.bind (run row5674Orientation.signs 8 0x632121306120321021b6b18432612190b430b0a6b396b2a3ba939063b062b93260329261326121903210a097b2a3ba93a6939063b9326032))).map Grid.toRows)
private def box5674_9_gram31_run16 : Option (Grid 12) := box5674_9_gram31_run16Rows.map Grid.ofRows
private theorem box5674_9_gram31_run16_eq : (box5674_9_gram31_run8.bind (run row5674Orientation.signs 8 0x632121306120321021b6b18432612190b430b0a6b396b2a3ba939063b062b93260329261326121903210a097b2a3ba93a6939063b9326032)) = box5674_9_gram31_run16 := by decide +kernel

private def box5674_9_gram31_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram31_run16.bind (run row5674Orientation.signs 8 0x632121306120321021b6b18432612190b430b0a6b396b2a3ba939063b062b9326032926132612190))).map Grid.toRows)
private def box5674_9_gram31_run24 : Option (Grid 12) := box5674_9_gram31_run24Rows.map Grid.ofRows
private theorem box5674_9_gram31_run24_eq : (box5674_9_gram31_run16.bind (run row5674Orientation.signs 8 0x632121306120321021b6b18432612190b430b0a6b396b2a3ba939063b062b9326032926132612190)) = box5674_9_gram31_run24 := by decide +kernel

private def box5674_9_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram31_run24.bind (run row5674Orientation.signs 8 0x632121306120321021b6b18432612190b430b0a6b396b2a3))).map Grid.toRows)
private def box5674_9_gram31_run32 : Option (Grid 12) := box5674_9_gram31_run32Rows.map Grid.ofRows
private theorem box5674_9_gram31_run32_eq : (box5674_9_gram31_run24.bind (run row5674Orientation.signs 8 0x632121306120321021b6b18432612190b430b0a6b396b2a3)) = box5674_9_gram31_run32 := by decide +kernel

private def box5674_9_gram31_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram31_run32.bind (run row5674Orientation.signs 4 0x6321213061203210))).map Grid.toRows)
private def box5674_9_gram31_run40 : Option (Grid 12) := box5674_9_gram31_run40Rows.map Grid.ofRows
private theorem box5674_9_gram31_run40_eq : (box5674_9_gram31_run32.bind (run row5674Orientation.signs 4 0x6321213061203210)) = box5674_9_gram31_run40 := by decide +kernel

private theorem box5674_9_gram31_run : box5674_9_gram30_left.bind (run row5674Orientation.signs 44 0x632121306120321021b6b18432612190b430b0a6b396b2a3ba939063b062b93260329261326121903210a097b2a3ba93a6939063b9326032a29140919261326140312190a397b396a176a295a6937693b293a19390634391) = box5674_9_gram31_run40 :=
  run_from_eq row5674Orientation.signs 8 36 0x632121306120321021b6b18432612190b430b0a6b396b2a3ba939063b062b93260329261326121903210a097b2a3ba93a6939063b9326032a29140919261326140312190a397b396a176a295a6937693b293a19390634391 box5674_9_gram31_run0_eq (run_from_eq row5674Orientation.signs 8 28 0x632121306120321021b6b18432612190b430b0a6b396b2a3ba939063b062b93260329261326121903210a097b2a3ba93a6939063b9326032a29140919261326140312190a397b396 box5674_9_gram31_run8_eq (run_from_eq row5674Orientation.signs 8 20 0x632121306120321021b6b18432612190b430b0a6b396b2a3ba939063b062b93260329261326121903210a097b2a3ba93a6939063b9326032 box5674_9_gram31_run16_eq (run_from_eq row5674Orientation.signs 8 12 0x632121306120321021b6b18432612190b430b0a6b396b2a3ba939063b062b9326032926132612190 box5674_9_gram31_run24_eq (run_from_eq row5674Orientation.signs 8 4 0x632121306120321021b6b18432612190b430b0a6b396b2a3 box5674_9_gram31_run32_eq (box5674_9_gram31_run40_eq)))))

def box5674_9_gram31 : Tree 12 := .close 44 0x632121306120321021b6b18432612190b430b0a6b396b2a3ba939063b062b93260329261326121903210a097b2a3ba93a6939063b9326032a29140919261326140312190a397b396a176a295a6937693b293a19390634391
private theorem box5674_9_gram31_checked : box5674_9_gram31.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram30_left = true :=
  Tree.checkToFrom_close_eq box5674_9_gram31_run (by decide +kernel)

private def box5674_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram30_right.bind (run row5674Orientation.signs 8 0x921021b6b184b2a3b432429132919261429021304310a397b3963296a295ba93b293b93240919031))).map Grid.toRows)
private def box5674_9_gram32_run0 : Option (Grid 12) := box5674_9_gram32_run0Rows.map Grid.ofRows
private theorem box5674_9_gram32_run0_eq : (box5674_9_gram30_right.bind (run row5674Orientation.signs 8 0x921021b6b184b2a3b432429132919261429021304310a397b3963296a295ba93b293b93240919031)) = box5674_9_gram32_run0 := by decide +kernel

private def box5674_9_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram32_run0.bind (run row5674Orientation.signs 8 0x921021b6b184b2a3b432429132919261429021304310a397))).map Grid.toRows)
private def box5674_9_gram32_run8 : Option (Grid 12) := box5674_9_gram32_run8Rows.map Grid.ofRows
private theorem box5674_9_gram32_run8_eq : (box5674_9_gram32_run0.bind (run row5674Orientation.signs 8 0x921021b6b184b2a3b432429132919261429021304310a397)) = box5674_9_gram32_run8 := by decide +kernel

private def box5674_9_gram32_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram32_run8.bind (run row5674Orientation.signs 4 0x921021b6b184b2a3))).map Grid.toRows)
private def box5674_9_gram32_run16 : Option (Grid 12) := box5674_9_gram32_run16Rows.map Grid.ofRows
private theorem box5674_9_gram32_run16_eq : (box5674_9_gram32_run8.bind (run row5674Orientation.signs 4 0x921021b6b184b2a3)) = box5674_9_gram32_run16 := by decide +kernel

private theorem box5674_9_gram32_run : box5674_9_gram30_right.bind (run row5674Orientation.signs 20 0x921021b6b184b2a3b432429132919261429021304310a397b3963296a295ba93b293b93240919031) = box5674_9_gram32_run16 :=
  run_from_eq row5674Orientation.signs 8 12 0x921021b6b184b2a3b432429132919261429021304310a397b3963296a295ba93b293b93240919031 box5674_9_gram32_run0_eq (run_from_eq row5674Orientation.signs 8 4 0x921021b6b184b2a3b432429132919261429021304310a397 box5674_9_gram32_run8_eq (box5674_9_gram32_run16_eq))

def box5674_9_gram32 : Tree 12 := .close 20 0x921021b6b184b2a3b432429132919261429021304310a397b3963296a295ba93b293b93240919031
private theorem box5674_9_gram32_checked : box5674_9_gram32.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram30_right = true :=
  Tree.checkToFrom_close_eq box5674_9_gram32_run (by decide +kernel)

def box5674_9_gram30 : Tree 12 := .split 18 0x95b8987080918194987080918194987080418031403181947194b9324391409192619870 3 9 (-148343757278399) box5674_9_gram31 box5674_9_gram32
private theorem box5674_9_gram30_checked : box5674_9_gram30.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram29_left = true :=
  Tree.checkToFrom_split_eq box5674_9_gram30_run box5674_9_gram30_left_eq box5674_9_gram30_right_eq box5674_9_gram31_checked box5674_9_gram32_checked

private def box5674_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram29_right.bind (run row5674Orientation.signs 7 0xa29595b898708041403180434391))).map Grid.toRows)
private def box5674_9_gram33_run0 : Option (Grid 12) := box5674_9_gram33_run0Rows.map Grid.ofRows
private theorem box5674_9_gram33_run0_eq : (box5674_9_gram29_right.bind (run row5674Orientation.signs 7 0xa29595b898708041403180434391)) = box5674_9_gram33_run0 := by decide +kernel

private theorem box5674_9_gram33_run : box5674_9_gram29_right.bind (run row5674Orientation.signs 7 0xa29595b898708041403180434391) = box5674_9_gram33_run0 :=
  box5674_9_gram33_run0_eq

private def box5674_9_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram33_run0 0 0 3 9 (-148343757278399) false).map Grid.toRows)
private def box5674_9_gram33_left : Option (Grid 12) := box5674_9_gram33_leftRows.map Grid.ofRows
private theorem box5674_9_gram33_left_eq : splitChild? row5674Orientation.signs box5674_9_gram33_run0 0 0 3 9 (-148343757278399) false = box5674_9_gram33_left := by decide +kernel

private def box5674_9_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram33_run0 0 0 3 9 (-148343757278399) true).map Grid.toRows)
private def box5674_9_gram33_right : Option (Grid 12) := box5674_9_gram33_rightRows.map Grid.ofRows
private theorem box5674_9_gram33_right_eq : splitChild? row5674Orientation.signs box5674_9_gram33_run0 0 0 3 9 (-148343757278399) true = box5674_9_gram33_right := by decide +kernel

private def box5674_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram33_left.bind (run row5674Orientation.signs 8 0xba32ba91a291b26132612130321021b6b396a295b18495a2b291a291b921b430b396a2958194b184a1b3b2a3ba9395a2b162b062b932b291a2919870b430b396a295b184a1b395a2b162b062b9326032a2918041b4303210b0a6b396a1768194b2a3ba93a6937163b062b9326032a2914091326121909870a397a097b3967693b293a19390638043b93243919031))).map Grid.toRows)
private def box5674_9_gram34_run0 : Option (Grid 12) := box5674_9_gram34_run0Rows.map Grid.ofRows
private theorem box5674_9_gram34_run0_eq : (box5674_9_gram33_left.bind (run row5674Orientation.signs 8 0xba32ba91a291b26132612130321021b6b396a295b18495a2b291a291b921b430b396a2958194b184a1b3b2a3ba9395a2b162b062b932b291a2919870b430b396a295b184a1b395a2b162b062b9326032a2918041b4303210b0a6b396a1768194b2a3ba93a6937163b062b9326032a2914091326121909870a397a097b3967693b293a19390638043b93243919031)) = box5674_9_gram34_run0 := by decide +kernel

private def box5674_9_gram34_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram34_run0.bind (run row5674Orientation.signs 8 0xba32ba91a291b26132612130321021b6b396a295b18495a2b291a291b921b430b396a2958194b184a1b3b2a3ba9395a2b162b062b932b291a2919870b430b396a295b184a1b395a2b162b062b9326032a2918041b4303210b0a6b396a1768194b2a3ba93a6937163b062b9326032a2914091326121909870a397a097b396))).map Grid.toRows)
private def box5674_9_gram34_run8 : Option (Grid 12) := box5674_9_gram34_run8Rows.map Grid.ofRows
private theorem box5674_9_gram34_run8_eq : (box5674_9_gram34_run0.bind (run row5674Orientation.signs 8 0xba32ba91a291b26132612130321021b6b396a295b18495a2b291a291b921b430b396a2958194b184a1b3b2a3ba9395a2b162b062b932b291a2919870b430b396a295b184a1b395a2b162b062b9326032a2918041b4303210b0a6b396a1768194b2a3ba93a6937163b062b9326032a2914091326121909870a397a097b396)) = box5674_9_gram34_run8 := by decide +kernel

private def box5674_9_gram34_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram34_run8.bind (run row5674Orientation.signs 8 0xba32ba91a291b26132612130321021b6b396a295b18495a2b291a291b921b430b396a2958194b184a1b3b2a3ba9395a2b162b062b932b291a2919870b430b396a295b184a1b395a2b162b062b9326032a2918041b4303210b0a6b396a1768194b2a3ba93a6937163b062b9326032))).map Grid.toRows)
private def box5674_9_gram34_run16 : Option (Grid 12) := box5674_9_gram34_run16Rows.map Grid.ofRows
private theorem box5674_9_gram34_run16_eq : (box5674_9_gram34_run8.bind (run row5674Orientation.signs 8 0xba32ba91a291b26132612130321021b6b396a295b18495a2b291a291b921b430b396a2958194b184a1b3b2a3ba9395a2b162b062b932b291a2919870b430b396a295b184a1b395a2b162b062b9326032a2918041b4303210b0a6b396a1768194b2a3ba93a6937163b062b9326032)) = box5674_9_gram34_run16 := by decide +kernel

private def box5674_9_gram34_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram34_run16.bind (run row5674Orientation.signs 8 0xba32ba91a291b26132612130321021b6b396a295b18495a2b291a291b921b430b396a2958194b184a1b3b2a3ba9395a2b162b062b932b291a2919870b430b396a295b184a1b395a2b162b062b9326032a2918041b4303210b0a6b396a176))).map Grid.toRows)
private def box5674_9_gram34_run24 : Option (Grid 12) := box5674_9_gram34_run24Rows.map Grid.ofRows
private theorem box5674_9_gram34_run24_eq : (box5674_9_gram34_run16.bind (run row5674Orientation.signs 8 0xba32ba91a291b26132612130321021b6b396a295b18495a2b291a291b921b430b396a2958194b184a1b3b2a3ba9395a2b162b062b932b291a2919870b430b396a295b184a1b395a2b162b062b9326032a2918041b4303210b0a6b396a176)) = box5674_9_gram34_run24 := by decide +kernel

private def box5674_9_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram34_run24.bind (run row5674Orientation.signs 8 0xba32ba91a291b26132612130321021b6b396a295b18495a2b291a291b921b430b396a2958194b184a1b3b2a3ba9395a2b162b062b932b291a2919870b430b396a295b184a1b395a2b162b062b932))).map Grid.toRows)
private def box5674_9_gram34_run32 : Option (Grid 12) := box5674_9_gram34_run32Rows.map Grid.ofRows
private theorem box5674_9_gram34_run32_eq : (box5674_9_gram34_run24.bind (run row5674Orientation.signs 8 0xba32ba91a291b26132612130321021b6b396a295b18495a2b291a291b921b430b396a2958194b184a1b3b2a3ba9395a2b162b062b932b291a2919870b430b396a295b184a1b395a2b162b062b932)) = box5674_9_gram34_run32 := by decide +kernel

private def box5674_9_gram34_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram34_run32.bind (run row5674Orientation.signs 8 0xba32ba91a291b26132612130321021b6b396a295b18495a2b291a291b921b430b396a2958194b184a1b3b2a3ba9395a2b162b062b932b291a2919870b430))).map Grid.toRows)
private def box5674_9_gram34_run40 : Option (Grid 12) := box5674_9_gram34_run40Rows.map Grid.ofRows
private theorem box5674_9_gram34_run40_eq : (box5674_9_gram34_run32.bind (run row5674Orientation.signs 8 0xba32ba91a291b26132612130321021b6b396a295b18495a2b291a291b921b430b396a2958194b184a1b3b2a3ba9395a2b162b062b932b291a2919870b430)) = box5674_9_gram34_run40 := by decide +kernel

private def box5674_9_gram34_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram34_run40.bind (run row5674Orientation.signs 8 0xba32ba91a291b26132612130321021b6b396a295b18495a2b291a291b921b430b396a2958194b184a1b3b2a3ba93))).map Grid.toRows)
private def box5674_9_gram34_run48 : Option (Grid 12) := box5674_9_gram34_run48Rows.map Grid.ofRows
private theorem box5674_9_gram34_run48_eq : (box5674_9_gram34_run40.bind (run row5674Orientation.signs 8 0xba32ba91a291b26132612130321021b6b396a295b18495a2b291a291b921b430b396a2958194b184a1b3b2a3ba93)) = box5674_9_gram34_run48 := by decide +kernel

private def box5674_9_gram34_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram34_run48.bind (run row5674Orientation.signs 8 0xba32ba91a291b26132612130321021b6b396a295b18495a2b291a291b921))).map Grid.toRows)
private def box5674_9_gram34_run56 : Option (Grid 12) := box5674_9_gram34_run56Rows.map Grid.ofRows
private theorem box5674_9_gram34_run56_eq : (box5674_9_gram34_run48.bind (run row5674Orientation.signs 8 0xba32ba91a291b26132612130321021b6b396a295b18495a2b291a291b921)) = box5674_9_gram34_run56 := by decide +kernel

private def box5674_9_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram34_run56.bind (run row5674Orientation.signs 7 0xba32ba91a291b261326121303210))).map Grid.toRows)
private def box5674_9_gram34_run64 : Option (Grid 12) := box5674_9_gram34_run64Rows.map Grid.ofRows
private theorem box5674_9_gram34_run64_eq : (box5674_9_gram34_run56.bind (run row5674Orientation.signs 7 0xba32ba91a291b261326121303210)) = box5674_9_gram34_run64 := by decide +kernel

private theorem box5674_9_gram34_run : box5674_9_gram33_left.bind (run row5674Orientation.signs 71 0xba32ba91a291b26132612130321021b6b396a295b18495a2b291a291b921b430b396a2958194b184a1b3b2a3ba9395a2b162b062b932b291a2919870b430b396a295b184a1b395a2b162b062b9326032a2918041b4303210b0a6b396a1768194b2a3ba93a6937163b062b9326032a2914091326121909870a397a097b3967693b293a19390638043b93243919031) = box5674_9_gram34_run64 :=
  run_from_eq row5674Orientation.signs 8 63 0xba32ba91a291b26132612130321021b6b396a295b18495a2b291a291b921b430b396a2958194b184a1b3b2a3ba9395a2b162b062b932b291a2919870b430b396a295b184a1b395a2b162b062b9326032a2918041b4303210b0a6b396a1768194b2a3ba93a6937163b062b9326032a2914091326121909870a397a097b3967693b293a19390638043b93243919031 box5674_9_gram34_run0_eq (run_from_eq row5674Orientation.signs 8 55 0xba32ba91a291b26132612130321021b6b396a295b18495a2b291a291b921b430b396a2958194b184a1b3b2a3ba9395a2b162b062b932b291a2919870b430b396a295b184a1b395a2b162b062b9326032a2918041b4303210b0a6b396a1768194b2a3ba93a6937163b062b9326032a2914091326121909870a397a097b396 box5674_9_gram34_run8_eq (run_from_eq row5674Orientation.signs 8 47 0xba32ba91a291b26132612130321021b6b396a295b18495a2b291a291b921b430b396a2958194b184a1b3b2a3ba9395a2b162b062b932b291a2919870b430b396a295b184a1b395a2b162b062b9326032a2918041b4303210b0a6b396a1768194b2a3ba93a6937163b062b9326032 box5674_9_gram34_run16_eq (run_from_eq row5674Orientation.signs 8 39 0xba32ba91a291b26132612130321021b6b396a295b18495a2b291a291b921b430b396a2958194b184a1b3b2a3ba9395a2b162b062b932b291a2919870b430b396a295b184a1b395a2b162b062b9326032a2918041b4303210b0a6b396a176 box5674_9_gram34_run24_eq (run_from_eq row5674Orientation.signs 8 31 0xba32ba91a291b26132612130321021b6b396a295b18495a2b291a291b921b430b396a2958194b184a1b3b2a3ba9395a2b162b062b932b291a2919870b430b396a295b184a1b395a2b162b062b932 box5674_9_gram34_run32_eq (run_from_eq row5674Orientation.signs 8 23 0xba32ba91a291b26132612130321021b6b396a295b18495a2b291a291b921b430b396a2958194b184a1b3b2a3ba9395a2b162b062b932b291a2919870b430 box5674_9_gram34_run40_eq (run_from_eq row5674Orientation.signs 8 15 0xba32ba91a291b26132612130321021b6b396a295b18495a2b291a291b921b430b396a2958194b184a1b3b2a3ba93 box5674_9_gram34_run48_eq (run_from_eq row5674Orientation.signs 8 7 0xba32ba91a291b26132612130321021b6b396a295b18495a2b291a291b921 box5674_9_gram34_run56_eq (box5674_9_gram34_run64_eq))))))))

def box5674_9_gram34 : Tree 12 := .close 71 0xba32ba91a291b26132612130321021b6b396a295b18495a2b291a291b921b430b396a2958194b184a1b3b2a3ba9395a2b162b062b932b291a2919870b430b396a295b184a1b395a2b162b062b9326032a2918041b4303210b0a6b396a1768194b2a3ba93a6937163b062b9326032a2914091326121909870a397a097b3967693b293a19390638043b93243919031
private theorem box5674_9_gram34_checked : box5674_9_gram34.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram33_left = true :=
  Tree.checkToFrom_close_eq box5674_9_gram34_run (by decide +kernel)

private def box5674_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram33_right.bind (run row5674Orientation.signs 8 0x92a5a2b3b2a3ba329521213051a9b3a2ba52a1323210a295a2b351b3b2a3ba9395a2b162b93221303210a2b3b2a3ba932130a397b3963296a293a193b932))).map Grid.toRows)
private def box5674_9_gram35_run0 : Option (Grid 12) := box5674_9_gram35_run0Rows.map Grid.ofRows
private theorem box5674_9_gram35_run0_eq : (box5674_9_gram33_right.bind (run row5674Orientation.signs 8 0x92a5a2b3b2a3ba329521213051a9b3a2ba52a1323210a295a2b351b3b2a3ba9395a2b162b93221303210a2b3b2a3ba932130a397b3963296a293a193b932)) = box5674_9_gram35_run0 := by decide +kernel

private def box5674_9_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram35_run0.bind (run row5674Orientation.signs 8 0x92a5a2b3b2a3ba329521213051a9b3a2ba52a1323210a295a2b351b3b2a3ba9395a2b162b93221303210a2b3b2a3))).map Grid.toRows)
private def box5674_9_gram35_run8 : Option (Grid 12) := box5674_9_gram35_run8Rows.map Grid.ofRows
private theorem box5674_9_gram35_run8_eq : (box5674_9_gram35_run0.bind (run row5674Orientation.signs 8 0x92a5a2b3b2a3ba329521213051a9b3a2ba52a1323210a295a2b351b3b2a3ba9395a2b162b93221303210a2b3b2a3)) = box5674_9_gram35_run8 := by decide +kernel

private def box5674_9_gram35_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram35_run8.bind (run row5674Orientation.signs 8 0x92a5a2b3b2a3ba329521213051a9b3a2ba52a1323210a295a2b351b3b2a3))).map Grid.toRows)
private def box5674_9_gram35_run16 : Option (Grid 12) := box5674_9_gram35_run16Rows.map Grid.ofRows
private theorem box5674_9_gram35_run16_eq : (box5674_9_gram35_run8.bind (run row5674Orientation.signs 8 0x92a5a2b3b2a3ba329521213051a9b3a2ba52a1323210a295a2b351b3b2a3)) = box5674_9_gram35_run16 := by decide +kernel

private def box5674_9_gram35_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram35_run16.bind (run row5674Orientation.signs 7 0x92a5a2b3b2a3ba329521213051a9))).map Grid.toRows)
private def box5674_9_gram35_run24 : Option (Grid 12) := box5674_9_gram35_run24Rows.map Grid.ofRows
private theorem box5674_9_gram35_run24_eq : (box5674_9_gram35_run16.bind (run row5674Orientation.signs 7 0x92a5a2b3b2a3ba329521213051a9)) = box5674_9_gram35_run24 := by decide +kernel

private theorem box5674_9_gram35_run : box5674_9_gram33_right.bind (run row5674Orientation.signs 31 0x92a5a2b3b2a3ba329521213051a9b3a2ba52a1323210a295a2b351b3b2a3ba9395a2b162b93221303210a2b3b2a3ba932130a397b3963296a293a193b932) = box5674_9_gram35_run24 :=
  run_from_eq row5674Orientation.signs 8 23 0x92a5a2b3b2a3ba329521213051a9b3a2ba52a1323210a295a2b351b3b2a3ba9395a2b162b93221303210a2b3b2a3ba932130a397b3963296a293a193b932 box5674_9_gram35_run0_eq (run_from_eq row5674Orientation.signs 8 15 0x92a5a2b3b2a3ba329521213051a9b3a2ba52a1323210a295a2b351b3b2a3ba9395a2b162b93221303210a2b3b2a3 box5674_9_gram35_run8_eq (run_from_eq row5674Orientation.signs 8 7 0x92a5a2b3b2a3ba329521213051a9b3a2ba52a1323210a295a2b351b3b2a3 box5674_9_gram35_run16_eq (box5674_9_gram35_run24_eq)))

def box5674_9_gram35 : Tree 12 := .close 31 0x92a5a2b3b2a3ba329521213051a9b3a2ba52a1323210a295a2b351b3b2a3ba9395a2b162b93221303210a2b3b2a3ba932130a397b3963296a293a193b932
private theorem box5674_9_gram35_checked : box5674_9_gram35.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram33_right = true :=
  Tree.checkToFrom_close_eq box5674_9_gram35_run (by decide +kernel)

def box5674_9_gram33 : Tree 12 := .split 7 0xa29595b898708041403180434391 3 9 (-148343757278399) box5674_9_gram34 box5674_9_gram35
private theorem box5674_9_gram33_checked : box5674_9_gram33.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram29_right = true :=
  Tree.checkToFrom_split_eq box5674_9_gram33_run box5674_9_gram33_left_eq box5674_9_gram33_right_eq box5674_9_gram34_checked box5674_9_gram35_checked

def box5674_9_gram29 : Tree 12 := .split 5 0xa1b3a063b162a697a397 1 9 (44353861350717) box5674_9_gram30 box5674_9_gram33
private theorem box5674_9_gram29_checked : box5674_9_gram29.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram28_left = true :=
  Tree.checkToFrom_split_eq box5674_9_gram29_run box5674_9_gram29_left_eq box5674_9_gram29_right_eq box5674_9_gram30_checked box5674_9_gram33_checked

private def box5674_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram28_right.bind (run row5674Orientation.signs 2 0xa295a397))).map Grid.toRows)
private def box5674_9_gram36_run0 : Option (Grid 12) := box5674_9_gram36_run0Rows.map Grid.ofRows
private theorem box5674_9_gram36_run0_eq : (box5674_9_gram28_right.bind (run row5674Orientation.signs 2 0xa295a397)) = box5674_9_gram36_run0 := by decide +kernel

private theorem box5674_9_gram36_run : box5674_9_gram28_right.bind (run row5674Orientation.signs 2 0xa295a397) = box5674_9_gram36_run0 :=
  box5674_9_gram36_run0_eq

private def box5674_9_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram36_run0 0 0 1 9 (44353861350717) false).map Grid.toRows)
private def box5674_9_gram36_left : Option (Grid 12) := box5674_9_gram36_leftRows.map Grid.ofRows
private theorem box5674_9_gram36_left_eq : splitChild? row5674Orientation.signs box5674_9_gram36_run0 0 0 1 9 (44353861350717) false = box5674_9_gram36_left := by decide +kernel

private def box5674_9_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram36_run0 0 0 1 9 (44353861350717) true).map Grid.toRows)
private def box5674_9_gram36_right : Option (Grid 12) := box5674_9_gram36_rightRows.map Grid.ofRows
private theorem box5674_9_gram36_right_eq : splitChild? row5674Orientation.signs box5674_9_gram36_run0 0 0 1 9 (44353861350717) true = box5674_9_gram36_right := by decide +kernel

private def box5674_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram36_left.bind (run row5674Orientation.signs 8 0x819498708041819440319870a17380434391409192617190))).map Grid.toRows)
private def box5674_9_gram37_run0 : Option (Grid 12) := box5674_9_gram37_run0Rows.map Grid.ofRows
private theorem box5674_9_gram37_run0_eq : (box5674_9_gram36_left.bind (run row5674Orientation.signs 8 0x819498708041819440319870a17380434391409192617190)) = box5674_9_gram37_run0 := by decide +kernel

private def box5674_9_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram37_run0.bind (run row5674Orientation.signs 4 0x8194987080418194))).map Grid.toRows)
private def box5674_9_gram37_run8 : Option (Grid 12) := box5674_9_gram37_run8Rows.map Grid.ofRows
private theorem box5674_9_gram37_run8_eq : (box5674_9_gram37_run0.bind (run row5674Orientation.signs 4 0x8194987080418194)) = box5674_9_gram37_run8 := by decide +kernel

private theorem box5674_9_gram37_run : box5674_9_gram36_left.bind (run row5674Orientation.signs 12 0x819498708041819440319870a17380434391409192617190) = box5674_9_gram37_run8 :=
  run_from_eq row5674Orientation.signs 8 4 0x819498708041819440319870a17380434391409192617190 box5674_9_gram37_run0_eq (box5674_9_gram37_run8_eq)

private def box5674_9_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram37_run8 0 0 3 9 (-148343757278399) false).map Grid.toRows)
private def box5674_9_gram37_left : Option (Grid 12) := box5674_9_gram37_leftRows.map Grid.ofRows
private theorem box5674_9_gram37_left_eq : splitChild? row5674Orientation.signs box5674_9_gram37_run8 0 0 3 9 (-148343757278399) false = box5674_9_gram37_left := by decide +kernel

private def box5674_9_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram37_run8 0 0 3 9 (-148343757278399) true).map Grid.toRows)
private def box5674_9_gram37_right : Option (Grid 12) := box5674_9_gram37_rightRows.map Grid.ofRows
private theorem box5674_9_gram37_right_eq : splitChild? row5674Orientation.signs box5674_9_gram37_run8 0 0 3 9 (-148343757278399) true = box5674_9_gram37_right := by decide +kernel

private def box5674_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram37_left.bind (run row5674Orientation.signs 8 0x92739372973292b1b96121303210329721b672a5a295b184729395a2b162b291a291926175902190b4303210b0a6b396a2958194b184906395a2b0625062b932b432a1326032b291a291926132614290219098703210a097a176a2958194b1847163a0639063804395a2b932b4326032a291429180914091926132614031429021909870a697b396a176a6937693b293906380434391))).map Grid.toRows)
private def box5674_9_gram38_run0 : Option (Grid 12) := box5674_9_gram38_run0Rows.map Grid.ofRows
private theorem box5674_9_gram38_run0_eq : (box5674_9_gram37_left.bind (run row5674Orientation.signs 8 0x92739372973292b1b96121303210329721b672a5a295b184729395a2b162b291a291926175902190b4303210b0a6b396a2958194b184906395a2b0625062b932b432a1326032b291a291926132614290219098703210a097a176a2958194b1847163a0639063804395a2b932b4326032a291429180914091926132614031429021909870a697b396a176a6937693b293906380434391)) = box5674_9_gram38_run0 := by decide +kernel

private def box5674_9_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram38_run0.bind (run row5674Orientation.signs 8 0x92739372973292b1b96121303210329721b672a5a295b184729395a2b162b291a291926175902190b4303210b0a6b396a2958194b184906395a2b0625062b932b432a1326032b291a291926132614290219098703210a097a176a2958194b1847163a0639063804395a2b932b4326032a291429180914091926132614031429021909870a697))).map Grid.toRows)
private def box5674_9_gram38_run8 : Option (Grid 12) := box5674_9_gram38_run8Rows.map Grid.ofRows
private theorem box5674_9_gram38_run8_eq : (box5674_9_gram38_run0.bind (run row5674Orientation.signs 8 0x92739372973292b1b96121303210329721b672a5a295b184729395a2b162b291a291926175902190b4303210b0a6b396a2958194b184906395a2b0625062b932b432a1326032b291a291926132614290219098703210a097a176a2958194b1847163a0639063804395a2b932b4326032a291429180914091926132614031429021909870a697)) = box5674_9_gram38_run8 := by decide +kernel

private def box5674_9_gram38_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram38_run8.bind (run row5674Orientation.signs 8 0x92739372973292b1b96121303210329721b672a5a295b184729395a2b162b291a291926175902190b4303210b0a6b396a2958194b184906395a2b0625062b932b432a1326032b291a291926132614290219098703210a097a176a2958194b1847163a0639063804395a2b932b4326032a29142918091))).map Grid.toRows)
private def box5674_9_gram38_run16 : Option (Grid 12) := box5674_9_gram38_run16Rows.map Grid.ofRows
private theorem box5674_9_gram38_run16_eq : (box5674_9_gram38_run8.bind (run row5674Orientation.signs 8 0x92739372973292b1b96121303210329721b672a5a295b184729395a2b162b291a291926175902190b4303210b0a6b396a2958194b184906395a2b0625062b932b432a1326032b291a291926132614290219098703210a097a176a2958194b1847163a0639063804395a2b932b4326032a29142918091)) = box5674_9_gram38_run16 := by decide +kernel

private def box5674_9_gram38_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram38_run16.bind (run row5674Orientation.signs 8 0x92739372973292b1b96121303210329721b672a5a295b184729395a2b162b291a291926175902190b4303210b0a6b396a2958194b184906395a2b0625062b932b432a1326032b291a291926132614290219098703210a097a176a2958194b1847163a0639063))).map Grid.toRows)
private def box5674_9_gram38_run24 : Option (Grid 12) := box5674_9_gram38_run24Rows.map Grid.ofRows
private theorem box5674_9_gram38_run24_eq : (box5674_9_gram38_run16.bind (run row5674Orientation.signs 8 0x92739372973292b1b96121303210329721b672a5a295b184729395a2b162b291a291926175902190b4303210b0a6b396a2958194b184906395a2b0625062b932b432a1326032b291a291926132614290219098703210a097a176a2958194b1847163a0639063)) = box5674_9_gram38_run24 := by decide +kernel

private def box5674_9_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram38_run24.bind (run row5674Orientation.signs 8 0x92739372973292b1b96121303210329721b672a5a295b184729395a2b162b291a291926175902190b4303210b0a6b396a2958194b184906395a2b0625062b932b432a1326032b291a291926132614290219098703210))).map Grid.toRows)
private def box5674_9_gram38_run32 : Option (Grid 12) := box5674_9_gram38_run32Rows.map Grid.ofRows
private theorem box5674_9_gram38_run32_eq : (box5674_9_gram38_run24.bind (run row5674Orientation.signs 8 0x92739372973292b1b96121303210329721b672a5a295b184729395a2b162b291a291926175902190b4303210b0a6b396a2958194b184906395a2b0625062b932b432a1326032b291a291926132614290219098703210)) = box5674_9_gram38_run32 := by decide +kernel

private def box5674_9_gram38_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram38_run32.bind (run row5674Orientation.signs 8 0x92739372973292b1b96121303210329721b672a5a295b184729395a2b162b291a291926175902190b4303210b0a6b396a2958194b184906395a2b0625062b932b432a1326032))).map Grid.toRows)
private def box5674_9_gram38_run40 : Option (Grid 12) := box5674_9_gram38_run40Rows.map Grid.ofRows
private theorem box5674_9_gram38_run40_eq : (box5674_9_gram38_run32.bind (run row5674Orientation.signs 8 0x92739372973292b1b96121303210329721b672a5a295b184729395a2b162b291a291926175902190b4303210b0a6b396a2958194b184906395a2b0625062b932b432a1326032)) = box5674_9_gram38_run40 := by decide +kernel

private def box5674_9_gram38_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram38_run40.bind (run row5674Orientation.signs 8 0x92739372973292b1b96121303210329721b672a5a295b184729395a2b162b291a291926175902190b4303210b0a6b396a2958194b184))).map Grid.toRows)
private def box5674_9_gram38_run48 : Option (Grid 12) := box5674_9_gram38_run48Rows.map Grid.ofRows
private theorem box5674_9_gram38_run48_eq : (box5674_9_gram38_run40.bind (run row5674Orientation.signs 8 0x92739372973292b1b96121303210329721b672a5a295b184729395a2b162b291a291926175902190b4303210b0a6b396a2958194b184)) = box5674_9_gram38_run48 := by decide +kernel

private def box5674_9_gram38_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram38_run48.bind (run row5674Orientation.signs 8 0x92739372973292b1b96121303210329721b672a5a295b184729395a2b162b291a29192617590))).map Grid.toRows)
private def box5674_9_gram38_run56 : Option (Grid 12) := box5674_9_gram38_run56Rows.map Grid.ofRows
private theorem box5674_9_gram38_run56_eq : (box5674_9_gram38_run48.bind (run row5674Orientation.signs 8 0x92739372973292b1b96121303210329721b672a5a295b184729395a2b162b291a29192617590)) = box5674_9_gram38_run56 := by decide +kernel

private def box5674_9_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram38_run56.bind (run row5674Orientation.signs 8 0x92739372973292b1b96121303210329721b672a5a295))).map Grid.toRows)
private def box5674_9_gram38_run64 : Option (Grid 12) := box5674_9_gram38_run64Rows.map Grid.ofRows
private theorem box5674_9_gram38_run64_eq : (box5674_9_gram38_run56.bind (run row5674Orientation.signs 8 0x92739372973292b1b96121303210329721b672a5a295)) = box5674_9_gram38_run64 := by decide +kernel

private def box5674_9_gram38_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram38_run64.bind (run row5674Orientation.signs 3 0x927393729732))).map Grid.toRows)
private def box5674_9_gram38_run72 : Option (Grid 12) := box5674_9_gram38_run72Rows.map Grid.ofRows
private theorem box5674_9_gram38_run72_eq : (box5674_9_gram38_run64.bind (run row5674Orientation.signs 3 0x927393729732)) = box5674_9_gram38_run72 := by decide +kernel

private theorem box5674_9_gram38_run : box5674_9_gram37_left.bind (run row5674Orientation.signs 75 0x92739372973292b1b96121303210329721b672a5a295b184729395a2b162b291a291926175902190b4303210b0a6b396a2958194b184906395a2b0625062b932b432a1326032b291a291926132614290219098703210a097a176a2958194b1847163a0639063804395a2b932b4326032a291429180914091926132614031429021909870a697b396a176a6937693b293906380434391) = box5674_9_gram38_run72 :=
  run_from_eq row5674Orientation.signs 8 67 0x92739372973292b1b96121303210329721b672a5a295b184729395a2b162b291a291926175902190b4303210b0a6b396a2958194b184906395a2b0625062b932b432a1326032b291a291926132614290219098703210a097a176a2958194b1847163a0639063804395a2b932b4326032a291429180914091926132614031429021909870a697b396a176a6937693b293906380434391 box5674_9_gram38_run0_eq (run_from_eq row5674Orientation.signs 8 59 0x92739372973292b1b96121303210329721b672a5a295b184729395a2b162b291a291926175902190b4303210b0a6b396a2958194b184906395a2b0625062b932b432a1326032b291a291926132614290219098703210a097a176a2958194b1847163a0639063804395a2b932b4326032a291429180914091926132614031429021909870a697 box5674_9_gram38_run8_eq (run_from_eq row5674Orientation.signs 8 51 0x92739372973292b1b96121303210329721b672a5a295b184729395a2b162b291a291926175902190b4303210b0a6b396a2958194b184906395a2b0625062b932b432a1326032b291a291926132614290219098703210a097a176a2958194b1847163a0639063804395a2b932b4326032a29142918091 box5674_9_gram38_run16_eq (run_from_eq row5674Orientation.signs 8 43 0x92739372973292b1b96121303210329721b672a5a295b184729395a2b162b291a291926175902190b4303210b0a6b396a2958194b184906395a2b0625062b932b432a1326032b291a291926132614290219098703210a097a176a2958194b1847163a0639063 box5674_9_gram38_run24_eq (run_from_eq row5674Orientation.signs 8 35 0x92739372973292b1b96121303210329721b672a5a295b184729395a2b162b291a291926175902190b4303210b0a6b396a2958194b184906395a2b0625062b932b432a1326032b291a291926132614290219098703210 box5674_9_gram38_run32_eq (run_from_eq row5674Orientation.signs 8 27 0x92739372973292b1b96121303210329721b672a5a295b184729395a2b162b291a291926175902190b4303210b0a6b396a2958194b184906395a2b0625062b932b432a1326032 box5674_9_gram38_run40_eq (run_from_eq row5674Orientation.signs 8 19 0x92739372973292b1b96121303210329721b672a5a295b184729395a2b162b291a291926175902190b4303210b0a6b396a2958194b184 box5674_9_gram38_run48_eq (run_from_eq row5674Orientation.signs 8 11 0x92739372973292b1b96121303210329721b672a5a295b184729395a2b162b291a29192617590 box5674_9_gram38_run56_eq (run_from_eq row5674Orientation.signs 8 3 0x92739372973292b1b96121303210329721b672a5a295 box5674_9_gram38_run64_eq (box5674_9_gram38_run72_eq)))))))))

def box5674_9_gram38 : Tree 12 := .close 75 0x92739372973292b1b96121303210329721b672a5a295b184729395a2b162b291a291926175902190b4303210b0a6b396a2958194b184906395a2b0625062b932b432a1326032b291a291926132614290219098703210a097a176a2958194b1847163a0639063804395a2b932b4326032a291429180914091926132614031429021909870a697b396a176a6937693b293906380434391
private theorem box5674_9_gram38_checked : box5674_9_gram38.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram37_left = true :=
  Tree.checkToFrom_close_eq box5674_9_gram38_run (by decide +kernel)

private def box5674_9_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram37_right.bind (run row5674Orientation.signs 8 0xa1b3a1b2b3a2ba3232b1ba91a291b261b23121303210b396a176a295b184719395a2b162b932b432a1324291329192614290719021304310a397b39632967693b293a293b93240919031))).map Grid.toRows)
private def box5674_9_gram39_run0 : Option (Grid 12) := box5674_9_gram39_run0Rows.map Grid.ofRows
private theorem box5674_9_gram39_run0_eq : (box5674_9_gram37_right.bind (run row5674Orientation.signs 8 0xa1b3a1b2b3a2ba3232b1ba91a291b261b23121303210b396a176a295b184719395a2b162b932b432a1324291329192614290719021304310a397b39632967693b293a293b93240919031)) = box5674_9_gram39_run0 := by decide +kernel

private def box5674_9_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram39_run0.bind (run row5674Orientation.signs 8 0xa1b3a1b2b3a2ba3232b1ba91a291b261b23121303210b396a176a295b184719395a2b162b932b432a1324291329192614290719021304310a397))).map Grid.toRows)
private def box5674_9_gram39_run8 : Option (Grid 12) := box5674_9_gram39_run8Rows.map Grid.ofRows
private theorem box5674_9_gram39_run8_eq : (box5674_9_gram39_run0.bind (run row5674Orientation.signs 8 0xa1b3a1b2b3a2ba3232b1ba91a291b261b23121303210b396a176a295b184719395a2b162b932b432a1324291329192614290719021304310a397)) = box5674_9_gram39_run8 := by decide +kernel

private def box5674_9_gram39_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram39_run8.bind (run row5674Orientation.signs 8 0xa1b3a1b2b3a2ba3232b1ba91a291b261b23121303210b396a176a295b184719395a2b162b932b432a132))).map Grid.toRows)
private def box5674_9_gram39_run16 : Option (Grid 12) := box5674_9_gram39_run16Rows.map Grid.ofRows
private theorem box5674_9_gram39_run16_eq : (box5674_9_gram39_run8.bind (run row5674Orientation.signs 8 0xa1b3a1b2b3a2ba3232b1ba91a291b261b23121303210b396a176a295b184719395a2b162b932b432a132)) = box5674_9_gram39_run16 := by decide +kernel

private def box5674_9_gram39_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram39_run16.bind (run row5674Orientation.signs 8 0xa1b3a1b2b3a2ba3232b1ba91a291b261b23121303210b396a176))).map Grid.toRows)
private def box5674_9_gram39_run24 : Option (Grid 12) := box5674_9_gram39_run24Rows.map Grid.ofRows
private theorem box5674_9_gram39_run24_eq : (box5674_9_gram39_run16.bind (run row5674Orientation.signs 8 0xa1b3a1b2b3a2ba3232b1ba91a291b261b23121303210b396a176)) = box5674_9_gram39_run24 := by decide +kernel

private def box5674_9_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram39_run24.bind (run row5674Orientation.signs 5 0xa1b3a1b2b3a2ba3232b1))).map Grid.toRows)
private def box5674_9_gram39_run32 : Option (Grid 12) := box5674_9_gram39_run32Rows.map Grid.ofRows
private theorem box5674_9_gram39_run32_eq : (box5674_9_gram39_run24.bind (run row5674Orientation.signs 5 0xa1b3a1b2b3a2ba3232b1)) = box5674_9_gram39_run32 := by decide +kernel

private theorem box5674_9_gram39_run : box5674_9_gram37_right.bind (run row5674Orientation.signs 37 0xa1b3a1b2b3a2ba3232b1ba91a291b261b23121303210b396a176a295b184719395a2b162b932b432a1324291329192614290719021304310a397b39632967693b293a293b93240919031) = box5674_9_gram39_run32 :=
  run_from_eq row5674Orientation.signs 8 29 0xa1b3a1b2b3a2ba3232b1ba91a291b261b23121303210b396a176a295b184719395a2b162b932b432a1324291329192614290719021304310a397b39632967693b293a293b93240919031 box5674_9_gram39_run0_eq (run_from_eq row5674Orientation.signs 8 21 0xa1b3a1b2b3a2ba3232b1ba91a291b261b23121303210b396a176a295b184719395a2b162b932b432a1324291329192614290719021304310a397 box5674_9_gram39_run8_eq (run_from_eq row5674Orientation.signs 8 13 0xa1b3a1b2b3a2ba3232b1ba91a291b261b23121303210b396a176a295b184719395a2b162b932b432a132 box5674_9_gram39_run16_eq (run_from_eq row5674Orientation.signs 8 5 0xa1b3a1b2b3a2ba3232b1ba91a291b261b23121303210b396a176 box5674_9_gram39_run24_eq (box5674_9_gram39_run32_eq))))

def box5674_9_gram39 : Tree 12 := .close 37 0xa1b3a1b2b3a2ba3232b1ba91a291b261b23121303210b396a176a295b184719395a2b162b932b432a1324291329192614290719021304310a397b39632967693b293a293b93240919031
private theorem box5674_9_gram39_checked : box5674_9_gram39.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram37_right = true :=
  Tree.checkToFrom_close_eq box5674_9_gram39_run (by decide +kernel)

def box5674_9_gram37 : Tree 12 := .split 12 0x819498708041819440319870a17380434391409192617190 3 9 (-148343757278399) box5674_9_gram38 box5674_9_gram39
private theorem box5674_9_gram37_checked : box5674_9_gram37.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram36_left = true :=
  Tree.checkToFrom_split_eq box5674_9_gram37_run box5674_9_gram37_left_eq box5674_9_gram37_right_eq box5674_9_gram38_checked box5674_9_gram39_checked

private def box5674_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram36_right.bind (run row5674Orientation.signs 4 0x8041403180434391))).map Grid.toRows)
private def box5674_9_gram40_run0 : Option (Grid 12) := box5674_9_gram40_run0Rows.map Grid.ofRows
private theorem box5674_9_gram40_run0_eq : (box5674_9_gram36_right.bind (run row5674Orientation.signs 4 0x8041403180434391)) = box5674_9_gram40_run0 := by decide +kernel

private theorem box5674_9_gram40_run : box5674_9_gram36_right.bind (run row5674Orientation.signs 4 0x8041403180434391) = box5674_9_gram40_run0 :=
  box5674_9_gram40_run0_eq

private def box5674_9_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram40_run0 0 0 3 9 (-148343757278399) false).map Grid.toRows)
private def box5674_9_gram40_left : Option (Grid 12) := box5674_9_gram40_leftRows.map Grid.ofRows
private theorem box5674_9_gram40_left_eq : splitChild? row5674Orientation.signs box5674_9_gram40_run0 0 0 3 9 (-148343757278399) false = box5674_9_gram40_left := by decide +kernel

private def box5674_9_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram40_run0 0 0 3 9 (-148343757278399) true).map Grid.toRows)
private def box5674_9_gram40_right : Option (Grid 12) := box5674_9_gram40_rightRows.map Grid.ofRows
private theorem box5674_9_gram40_right_eq : splitChild? row5674Orientation.signs box5674_9_gram40_run0 0 0 3 9 (-148343757278399) true = box5674_9_gram40_right := by decide +kernel

private def box5674_9_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram40_left.bind (run row5674Orientation.signs 8 0x72a5759353b2b261b230b13021305320321053a7329772a5a295b184b04395a250626032a291b0317590b43021303297b39672a5b184a1b3729395a2b162b062b932b291a2917590b430a2958194b184a1b395a2b162b0625062b9326032b29121909870b4303210b0a6b396a295b18495a2b062b93260324391a29140913261804190312190b4303210b0a6a176a295819491737163a063b24395a2b06242914091429021909870a697a397b3967693b293a293a19390638043439140919031))).map Grid.toRows)
private def box5674_9_gram41_run0 : Option (Grid 12) := box5674_9_gram41_run0Rows.map Grid.ofRows
private theorem box5674_9_gram41_run0_eq : (box5674_9_gram40_left.bind (run row5674Orientation.signs 8 0x72a5759353b2b261b230b13021305320321053a7329772a5a295b184b04395a250626032a291b0317590b43021303297b39672a5b184a1b3729395a2b162b062b932b291a2917590b430a2958194b184a1b395a2b162b0625062b9326032b29121909870b4303210b0a6b396a295b18495a2b062b93260324391a29140913261804190312190b4303210b0a6a176a295819491737163a063b24395a2b06242914091429021909870a697a397b3967693b293a293a19390638043439140919031)) = box5674_9_gram41_run0 := by decide +kernel

private def box5674_9_gram41_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram41_run0.bind (run row5674Orientation.signs 8 0x72a5759353b2b261b230b13021305320321053a7329772a5a295b184b04395a250626032a291b0317590b43021303297b39672a5b184a1b3729395a2b162b062b932b291a2917590b430a2958194b184a1b395a2b162b0625062b9326032b29121909870b4303210b0a6b396a295b18495a2b062b93260324391a29140913261804190312190b4303210b0a6a176a295819491737163a063b24395a2b06242914091429021909870a697a397b3967693))).map Grid.toRows)
private def box5674_9_gram41_run8 : Option (Grid 12) := box5674_9_gram41_run8Rows.map Grid.ofRows
private theorem box5674_9_gram41_run8_eq : (box5674_9_gram41_run0.bind (run row5674Orientation.signs 8 0x72a5759353b2b261b230b13021305320321053a7329772a5a295b184b04395a250626032a291b0317590b43021303297b39672a5b184a1b3729395a2b162b062b932b291a2917590b430a2958194b184a1b395a2b162b0625062b9326032b29121909870b4303210b0a6b396a295b18495a2b062b93260324391a29140913261804190312190b4303210b0a6a176a295819491737163a063b24395a2b06242914091429021909870a697a397b3967693)) = box5674_9_gram41_run8 := by decide +kernel

private def box5674_9_gram41_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram41_run8.bind (run row5674Orientation.signs 8 0x72a5759353b2b261b230b13021305320321053a7329772a5a295b184b04395a250626032a291b0317590b43021303297b39672a5b184a1b3729395a2b162b062b932b291a2917590b430a2958194b184a1b395a2b162b0625062b9326032b29121909870b4303210b0a6b396a295b18495a2b062b93260324391a29140913261804190312190b4303210b0a6a176a295819491737163a063b24395a2b0624291))).map Grid.toRows)
private def box5674_9_gram41_run16 : Option (Grid 12) := box5674_9_gram41_run16Rows.map Grid.ofRows
private theorem box5674_9_gram41_run16_eq : (box5674_9_gram41_run8.bind (run row5674Orientation.signs 8 0x72a5759353b2b261b230b13021305320321053a7329772a5a295b184b04395a250626032a291b0317590b43021303297b39672a5b184a1b3729395a2b162b062b932b291a2917590b430a2958194b184a1b395a2b162b0625062b9326032b29121909870b4303210b0a6b396a295b18495a2b062b93260324391a29140913261804190312190b4303210b0a6a176a295819491737163a063b24395a2b0624291)) = box5674_9_gram41_run16 := by decide +kernel

private def box5674_9_gram41_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram41_run16.bind (run row5674Orientation.signs 8 0x72a5759353b2b261b230b13021305320321053a7329772a5a295b184b04395a250626032a291b0317590b43021303297b39672a5b184a1b3729395a2b162b062b932b291a2917590b430a2958194b184a1b395a2b162b0625062b9326032b29121909870b4303210b0a6b396a295b18495a2b062b93260324391a29140913261804190312190b4303210b0a6a176a295))).map Grid.toRows)
private def box5674_9_gram41_run24 : Option (Grid 12) := box5674_9_gram41_run24Rows.map Grid.ofRows
private theorem box5674_9_gram41_run24_eq : (box5674_9_gram41_run16.bind (run row5674Orientation.signs 8 0x72a5759353b2b261b230b13021305320321053a7329772a5a295b184b04395a250626032a291b0317590b43021303297b39672a5b184a1b3729395a2b162b062b932b291a2917590b430a2958194b184a1b395a2b162b0625062b9326032b29121909870b4303210b0a6b396a295b18495a2b062b93260324391a29140913261804190312190b4303210b0a6a176a295)) = box5674_9_gram41_run24 := by decide +kernel

private def box5674_9_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram41_run24.bind (run row5674Orientation.signs 8 0x72a5759353b2b261b230b13021305320321053a7329772a5a295b184b04395a250626032a291b0317590b43021303297b39672a5b184a1b3729395a2b162b062b932b291a2917590b430a2958194b184a1b395a2b162b0625062b9326032b29121909870b4303210b0a6b396a295b18495a2b062b93260324391a29140913261))).map Grid.toRows)
private def box5674_9_gram41_run32 : Option (Grid 12) := box5674_9_gram41_run32Rows.map Grid.ofRows
private theorem box5674_9_gram41_run32_eq : (box5674_9_gram41_run24.bind (run row5674Orientation.signs 8 0x72a5759353b2b261b230b13021305320321053a7329772a5a295b184b04395a250626032a291b0317590b43021303297b39672a5b184a1b3729395a2b162b062b932b291a2917590b430a2958194b184a1b395a2b162b0625062b9326032b29121909870b4303210b0a6b396a295b18495a2b062b93260324391a29140913261)) = box5674_9_gram41_run32 := by decide +kernel

private def box5674_9_gram41_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram41_run32.bind (run row5674Orientation.signs 8 0x72a5759353b2b261b230b13021305320321053a7329772a5a295b184b04395a250626032a291b0317590b43021303297b39672a5b184a1b3729395a2b162b062b932b291a2917590b430a2958194b184a1b395a2b162b0625062b9326032b29121909870b4303210b0a6b396a295b184))).map Grid.toRows)
private def box5674_9_gram41_run40 : Option (Grid 12) := box5674_9_gram41_run40Rows.map Grid.ofRows
private theorem box5674_9_gram41_run40_eq : (box5674_9_gram41_run32.bind (run row5674Orientation.signs 8 0x72a5759353b2b261b230b13021305320321053a7329772a5a295b184b04395a250626032a291b0317590b43021303297b39672a5b184a1b3729395a2b162b062b932b291a2917590b430a2958194b184a1b395a2b162b0625062b9326032b29121909870b4303210b0a6b396a295b184)) = box5674_9_gram41_run40 := by decide +kernel

private def box5674_9_gram41_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram41_run40.bind (run row5674Orientation.signs 8 0x72a5759353b2b261b230b13021305320321053a7329772a5a295b184b04395a250626032a291b0317590b43021303297b39672a5b184a1b3729395a2b162b062b932b291a2917590b430a2958194b184a1b395a2b162b0625062b9326032b291))).map Grid.toRows)
private def box5674_9_gram41_run48 : Option (Grid 12) := box5674_9_gram41_run48Rows.map Grid.ofRows
private theorem box5674_9_gram41_run48_eq : (box5674_9_gram41_run40.bind (run row5674Orientation.signs 8 0x72a5759353b2b261b230b13021305320321053a7329772a5a295b184b04395a250626032a291b0317590b43021303297b39672a5b184a1b3729395a2b162b062b932b291a2917590b430a2958194b184a1b395a2b162b0625062b9326032b291)) = box5674_9_gram41_run48 := by decide +kernel

private def box5674_9_gram41_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram41_run48.bind (run row5674Orientation.signs 8 0x72a5759353b2b261b230b13021305320321053a7329772a5a295b184b04395a250626032a291b0317590b43021303297b39672a5b184a1b3729395a2b162b062b932b291a2917590b430a2958194b184))).map Grid.toRows)
private def box5674_9_gram41_run56 : Option (Grid 12) := box5674_9_gram41_run56Rows.map Grid.ofRows
private theorem box5674_9_gram41_run56_eq : (box5674_9_gram41_run48.bind (run row5674Orientation.signs 8 0x72a5759353b2b261b230b13021305320321053a7329772a5a295b184b04395a250626032a291b0317590b43021303297b39672a5b184a1b3729395a2b162b062b932b291a2917590b430a2958194b184)) = box5674_9_gram41_run56 := by decide +kernel

private def box5674_9_gram41_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram41_run56.bind (run row5674Orientation.signs 8 0x72a5759353b2b261b230b13021305320321053a7329772a5a295b184b04395a250626032a291b0317590b43021303297b39672a5b184a1b3729395a2b162b062))).map Grid.toRows)
private def box5674_9_gram41_run64 : Option (Grid 12) := box5674_9_gram41_run64Rows.map Grid.ofRows
private theorem box5674_9_gram41_run64_eq : (box5674_9_gram41_run56.bind (run row5674Orientation.signs 8 0x72a5759353b2b261b230b13021305320321053a7329772a5a295b184b04395a250626032a291b0317590b43021303297b39672a5b184a1b3729395a2b162b062)) = box5674_9_gram41_run64 := by decide +kernel

private def box5674_9_gram41_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram41_run64.bind (run row5674Orientation.signs 8 0x72a5759353b2b261b230b13021305320321053a7329772a5a295b184b04395a250626032a291b0317590b43021303297))).map Grid.toRows)
private def box5674_9_gram41_run72 : Option (Grid 12) := box5674_9_gram41_run72Rows.map Grid.ofRows
private theorem box5674_9_gram41_run72_eq : (box5674_9_gram41_run64.bind (run row5674Orientation.signs 8 0x72a5759353b2b261b230b13021305320321053a7329772a5a295b184b04395a250626032a291b0317590b43021303297)) = box5674_9_gram41_run72 := by decide +kernel

private def box5674_9_gram41_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram41_run72.bind (run row5674Orientation.signs 8 0x72a5759353b2b261b230b13021305320321053a7329772a5a295b184b04395a2))).map Grid.toRows)
private def box5674_9_gram41_run80 : Option (Grid 12) := box5674_9_gram41_run80Rows.map Grid.ofRows
private theorem box5674_9_gram41_run80_eq : (box5674_9_gram41_run72.bind (run row5674Orientation.signs 8 0x72a5759353b2b261b230b13021305320321053a7329772a5a295b184b04395a2)) = box5674_9_gram41_run80 := by decide +kernel

private def box5674_9_gram41_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram41_run80.bind (run row5674Orientation.signs 8 0x72a5759353b2b261b230b13021305320))).map Grid.toRows)
private def box5674_9_gram41_run88 : Option (Grid 12) := box5674_9_gram41_run88Rows.map Grid.ofRows
private theorem box5674_9_gram41_run88_eq : (box5674_9_gram41_run80.bind (run row5674Orientation.signs 8 0x72a5759353b2b261b230b13021305320)) = box5674_9_gram41_run88 := by decide +kernel

private theorem box5674_9_gram41_run : box5674_9_gram40_left.bind (run row5674Orientation.signs 96 0x72a5759353b2b261b230b13021305320321053a7329772a5a295b184b04395a250626032a291b0317590b43021303297b39672a5b184a1b3729395a2b162b062b932b291a2917590b430a2958194b184a1b395a2b162b0625062b9326032b29121909870b4303210b0a6b396a295b18495a2b062b93260324391a29140913261804190312190b4303210b0a6a176a295819491737163a063b24395a2b06242914091429021909870a697a397b3967693b293a293a19390638043439140919031) = box5674_9_gram41_run88 :=
  run_from_eq row5674Orientation.signs 8 88 0x72a5759353b2b261b230b13021305320321053a7329772a5a295b184b04395a250626032a291b0317590b43021303297b39672a5b184a1b3729395a2b162b062b932b291a2917590b430a2958194b184a1b395a2b162b0625062b9326032b29121909870b4303210b0a6b396a295b18495a2b062b93260324391a29140913261804190312190b4303210b0a6a176a295819491737163a063b24395a2b06242914091429021909870a697a397b3967693b293a293a19390638043439140919031 box5674_9_gram41_run0_eq (run_from_eq row5674Orientation.signs 8 80 0x72a5759353b2b261b230b13021305320321053a7329772a5a295b184b04395a250626032a291b0317590b43021303297b39672a5b184a1b3729395a2b162b062b932b291a2917590b430a2958194b184a1b395a2b162b0625062b9326032b29121909870b4303210b0a6b396a295b18495a2b062b93260324391a29140913261804190312190b4303210b0a6a176a295819491737163a063b24395a2b06242914091429021909870a697a397b3967693 box5674_9_gram41_run8_eq (run_from_eq row5674Orientation.signs 8 72 0x72a5759353b2b261b230b13021305320321053a7329772a5a295b184b04395a250626032a291b0317590b43021303297b39672a5b184a1b3729395a2b162b062b932b291a2917590b430a2958194b184a1b395a2b162b0625062b9326032b29121909870b4303210b0a6b396a295b18495a2b062b93260324391a29140913261804190312190b4303210b0a6a176a295819491737163a063b24395a2b0624291 box5674_9_gram41_run16_eq (run_from_eq row5674Orientation.signs 8 64 0x72a5759353b2b261b230b13021305320321053a7329772a5a295b184b04395a250626032a291b0317590b43021303297b39672a5b184a1b3729395a2b162b062b932b291a2917590b430a2958194b184a1b395a2b162b0625062b9326032b29121909870b4303210b0a6b396a295b18495a2b062b93260324391a29140913261804190312190b4303210b0a6a176a295 box5674_9_gram41_run24_eq (run_from_eq row5674Orientation.signs 8 56 0x72a5759353b2b261b230b13021305320321053a7329772a5a295b184b04395a250626032a291b0317590b43021303297b39672a5b184a1b3729395a2b162b062b932b291a2917590b430a2958194b184a1b395a2b162b0625062b9326032b29121909870b4303210b0a6b396a295b18495a2b062b93260324391a29140913261 box5674_9_gram41_run32_eq (run_from_eq row5674Orientation.signs 8 48 0x72a5759353b2b261b230b13021305320321053a7329772a5a295b184b04395a250626032a291b0317590b43021303297b39672a5b184a1b3729395a2b162b062b932b291a2917590b430a2958194b184a1b395a2b162b0625062b9326032b29121909870b4303210b0a6b396a295b184 box5674_9_gram41_run40_eq (run_from_eq row5674Orientation.signs 8 40 0x72a5759353b2b261b230b13021305320321053a7329772a5a295b184b04395a250626032a291b0317590b43021303297b39672a5b184a1b3729395a2b162b062b932b291a2917590b430a2958194b184a1b395a2b162b0625062b9326032b291 box5674_9_gram41_run48_eq (run_from_eq row5674Orientation.signs 8 32 0x72a5759353b2b261b230b13021305320321053a7329772a5a295b184b04395a250626032a291b0317590b43021303297b39672a5b184a1b3729395a2b162b062b932b291a2917590b430a2958194b184 box5674_9_gram41_run56_eq (run_from_eq row5674Orientation.signs 8 24 0x72a5759353b2b261b230b13021305320321053a7329772a5a295b184b04395a250626032a291b0317590b43021303297b39672a5b184a1b3729395a2b162b062 box5674_9_gram41_run64_eq (run_from_eq row5674Orientation.signs 8 16 0x72a5759353b2b261b230b13021305320321053a7329772a5a295b184b04395a250626032a291b0317590b43021303297 box5674_9_gram41_run72_eq (run_from_eq row5674Orientation.signs 8 8 0x72a5759353b2b261b230b13021305320321053a7329772a5a295b184b04395a2 box5674_9_gram41_run80_eq (box5674_9_gram41_run88_eq)))))))))))

def box5674_9_gram41 : Tree 12 := .close 96 0x72a5759353b2b261b230b13021305320321053a7329772a5a295b184b04395a250626032a291b0317590b43021303297b39672a5b184a1b3729395a2b162b062b932b291a2917590b430a2958194b184a1b395a2b162b0625062b9326032b29121909870b4303210b0a6b396a295b18495a2b062b93260324391a29140913261804190312190b4303210b0a6a176a295819491737163a063b24395a2b06242914091429021909870a697a397b3967693b293a293a19390638043439140919031
private theorem box5674_9_gram41_checked : box5674_9_gram41.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram40_left = true :=
  Tree.checkToFrom_close_eq box5674_9_gram41_run (by decide +kernel)

private def box5674_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram40_right.bind (run row5674Orientation.signs 8 0x72a5759353b2b261b230213053203297b39672a5a295b184a2b3b2a3ba93729395a2b162b062b932b291b0317590b4302130321053a73297b39672a5a2958194b184a2b340b3b2a3ba937293906395a2b162b062b9326032b031403175909870b4302130321043a93297b39672a5a295b184a2b3b2a3ba937293906395a2b062b9326032a491b031b430213032103297b39672a5b184b091804140317590b430213043a9329772a5a2958194b184a2b3a1b3b2a3ba93729395a2b162b062b932a132a49175909870b430b396a2958194a2b3a1b3b2a3ba93906395a2b162b062b932a132603298703210b396a295a2b3b2a3ba93906395a25062b932603221303210b396a295a2b3b2a3ba9395a2b93221303210b396a295a2b3b2a3ba9395a2b9322130a397b3963296b293a293a193b932))).map Grid.toRows)
private def box5674_9_gram42_run0 : Option (Grid 12) := box5674_9_gram42_run0Rows.map Grid.ofRows
private theorem box5674_9_gram42_run0_eq : (box5674_9_gram40_right.bind (run row5674Orientation.signs 8 0x72a5759353b2b261b230213053203297b39672a5a295b184a2b3b2a3ba93729395a2b162b062b932b291b0317590b4302130321053a73297b39672a5a2958194b184a2b340b3b2a3ba937293906395a2b162b062b9326032b031403175909870b4302130321043a93297b39672a5a295b184a2b3b2a3ba937293906395a2b062b9326032a491b031b430213032103297b39672a5b184b091804140317590b430213043a9329772a5a2958194b184a2b3a1b3b2a3ba93729395a2b162b062b932a132a49175909870b430b396a2958194a2b3a1b3b2a3ba93906395a2b162b062b932a132603298703210b396a295a2b3b2a3ba93906395a25062b932603221303210b396a295a2b3b2a3ba9395a2b93221303210b396a295a2b3b2a3ba9395a2b9322130a397b3963296b293a293a193b932)) = box5674_9_gram42_run0 := by decide +kernel

private def box5674_9_gram42_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram42_run0.bind (run row5674Orientation.signs 8 0x72a5759353b2b261b230213053203297b39672a5a295b184a2b3b2a3ba93729395a2b162b062b932b291b0317590b4302130321053a73297b39672a5a2958194b184a2b340b3b2a3ba937293906395a2b162b062b9326032b031403175909870b4302130321043a93297b39672a5a295b184a2b3b2a3ba937293906395a2b062b9326032a491b031b430213032103297b39672a5b184b091804140317590b430213043a9329772a5a2958194b184a2b3a1b3b2a3ba93729395a2b162b062b932a132a49175909870b430b396a2958194a2b3a1b3b2a3ba93906395a2b162b062b932a132603298703210b396a295a2b3b2a3ba93906395a25062b932603221303210b396a295a2b3b2a3ba9395a2b93221303210b396a295a2b3b2a3ba9395a2b932))).map Grid.toRows)
private def box5674_9_gram42_run8 : Option (Grid 12) := box5674_9_gram42_run8Rows.map Grid.ofRows
private theorem box5674_9_gram42_run8_eq : (box5674_9_gram42_run0.bind (run row5674Orientation.signs 8 0x72a5759353b2b261b230213053203297b39672a5a295b184a2b3b2a3ba93729395a2b162b062b932b291b0317590b4302130321053a73297b39672a5a2958194b184a2b340b3b2a3ba937293906395a2b162b062b9326032b031403175909870b4302130321043a93297b39672a5a295b184a2b3b2a3ba937293906395a2b062b9326032a491b031b430213032103297b39672a5b184b091804140317590b430213043a9329772a5a2958194b184a2b3a1b3b2a3ba93729395a2b162b062b932a132a49175909870b430b396a2958194a2b3a1b3b2a3ba93906395a2b162b062b932a132603298703210b396a295a2b3b2a3ba93906395a25062b932603221303210b396a295a2b3b2a3ba9395a2b93221303210b396a295a2b3b2a3ba9395a2b932)) = box5674_9_gram42_run8 := by decide +kernel

private def box5674_9_gram42_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram42_run8.bind (run row5674Orientation.signs 8 0x72a5759353b2b261b230213053203297b39672a5a295b184a2b3b2a3ba93729395a2b162b062b932b291b0317590b4302130321053a73297b39672a5a2958194b184a2b340b3b2a3ba937293906395a2b162b062b9326032b031403175909870b4302130321043a93297b39672a5a295b184a2b3b2a3ba937293906395a2b062b9326032a491b031b430213032103297b39672a5b184b091804140317590b430213043a9329772a5a2958194b184a2b3a1b3b2a3ba93729395a2b162b062b932a132a49175909870b430b396a2958194a2b3a1b3b2a3ba93906395a2b162b062b932a132603298703210b396a295a2b3b2a3ba93906395a25062b932603221303210b396a295a2b3b2a3ba9395a2b9322130))).map Grid.toRows)
private def box5674_9_gram42_run16 : Option (Grid 12) := box5674_9_gram42_run16Rows.map Grid.ofRows
private theorem box5674_9_gram42_run16_eq : (box5674_9_gram42_run8.bind (run row5674Orientation.signs 8 0x72a5759353b2b261b230213053203297b39672a5a295b184a2b3b2a3ba93729395a2b162b062b932b291b0317590b4302130321053a73297b39672a5a2958194b184a2b340b3b2a3ba937293906395a2b162b062b9326032b031403175909870b4302130321043a93297b39672a5a295b184a2b3b2a3ba937293906395a2b062b9326032a491b031b430213032103297b39672a5b184b091804140317590b430213043a9329772a5a2958194b184a2b3a1b3b2a3ba93729395a2b162b062b932a132a49175909870b430b396a2958194a2b3a1b3b2a3ba93906395a2b162b062b932a132603298703210b396a295a2b3b2a3ba93906395a25062b932603221303210b396a295a2b3b2a3ba9395a2b9322130)) = box5674_9_gram42_run16 := by decide +kernel

private def box5674_9_gram42_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram42_run16.bind (run row5674Orientation.signs 8 0x72a5759353b2b261b230213053203297b39672a5a295b184a2b3b2a3ba93729395a2b162b062b932b291b0317590b4302130321053a73297b39672a5a2958194b184a2b340b3b2a3ba937293906395a2b162b062b9326032b031403175909870b4302130321043a93297b39672a5a295b184a2b3b2a3ba937293906395a2b062b9326032a491b031b430213032103297b39672a5b184b091804140317590b430213043a9329772a5a2958194b184a2b3a1b3b2a3ba93729395a2b162b062b932a132a49175909870b430b396a2958194a2b3a1b3b2a3ba93906395a2b162b062b932a132603298703210b396a295a2b3b2a3ba93906395a25062b932603221303210))).map Grid.toRows)
private def box5674_9_gram42_run24 : Option (Grid 12) := box5674_9_gram42_run24Rows.map Grid.ofRows
private theorem box5674_9_gram42_run24_eq : (box5674_9_gram42_run16.bind (run row5674Orientation.signs 8 0x72a5759353b2b261b230213053203297b39672a5a295b184a2b3b2a3ba93729395a2b162b062b932b291b0317590b4302130321053a73297b39672a5a2958194b184a2b340b3b2a3ba937293906395a2b162b062b9326032b031403175909870b4302130321043a93297b39672a5a295b184a2b3b2a3ba937293906395a2b062b9326032a491b031b430213032103297b39672a5b184b091804140317590b430213043a9329772a5a2958194b184a2b3a1b3b2a3ba93729395a2b162b062b932a132a49175909870b430b396a2958194a2b3a1b3b2a3ba93906395a2b162b062b932a132603298703210b396a295a2b3b2a3ba93906395a25062b932603221303210)) = box5674_9_gram42_run24 := by decide +kernel

private def box5674_9_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram42_run24.bind (run row5674Orientation.signs 8 0x72a5759353b2b261b230213053203297b39672a5a295b184a2b3b2a3ba93729395a2b162b062b932b291b0317590b4302130321053a73297b39672a5a2958194b184a2b340b3b2a3ba937293906395a2b162b062b9326032b031403175909870b4302130321043a93297b39672a5a295b184a2b3b2a3ba937293906395a2b062b9326032a491b031b430213032103297b39672a5b184b091804140317590b430213043a9329772a5a2958194b184a2b3a1b3b2a3ba93729395a2b162b062b932a132a49175909870b430b396a2958194a2b3a1b3b2a3ba93906395a2b162b062b932a132603298703210b396a295a2b3b2a3))).map Grid.toRows)
private def box5674_9_gram42_run32 : Option (Grid 12) := box5674_9_gram42_run32Rows.map Grid.ofRows
private theorem box5674_9_gram42_run32_eq : (box5674_9_gram42_run24.bind (run row5674Orientation.signs 8 0x72a5759353b2b261b230213053203297b39672a5a295b184a2b3b2a3ba93729395a2b162b062b932b291b0317590b4302130321053a73297b39672a5a2958194b184a2b340b3b2a3ba937293906395a2b162b062b9326032b031403175909870b4302130321043a93297b39672a5a295b184a2b3b2a3ba937293906395a2b062b9326032a491b031b430213032103297b39672a5b184b091804140317590b430213043a9329772a5a2958194b184a2b3a1b3b2a3ba93729395a2b162b062b932a132a49175909870b430b396a2958194a2b3a1b3b2a3ba93906395a2b162b062b932a132603298703210b396a295a2b3b2a3)) = box5674_9_gram42_run32 := by decide +kernel

private def box5674_9_gram42_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram42_run32.bind (run row5674Orientation.signs 8 0x72a5759353b2b261b230213053203297b39672a5a295b184a2b3b2a3ba93729395a2b162b062b932b291b0317590b4302130321053a73297b39672a5a2958194b184a2b340b3b2a3ba937293906395a2b162b062b9326032b031403175909870b4302130321043a93297b39672a5a295b184a2b3b2a3ba937293906395a2b062b9326032a491b031b430213032103297b39672a5b184b091804140317590b430213043a9329772a5a2958194b184a2b3a1b3b2a3ba93729395a2b162b062b932a132a49175909870b430b396a2958194a2b3a1b3b2a3ba93906395a2b162b062b932))).map Grid.toRows)
private def box5674_9_gram42_run40 : Option (Grid 12) := box5674_9_gram42_run40Rows.map Grid.ofRows
private theorem box5674_9_gram42_run40_eq : (box5674_9_gram42_run32.bind (run row5674Orientation.signs 8 0x72a5759353b2b261b230213053203297b39672a5a295b184a2b3b2a3ba93729395a2b162b062b932b291b0317590b4302130321053a73297b39672a5a2958194b184a2b340b3b2a3ba937293906395a2b162b062b9326032b031403175909870b4302130321043a93297b39672a5a295b184a2b3b2a3ba937293906395a2b062b9326032a491b031b430213032103297b39672a5b184b091804140317590b430213043a9329772a5a2958194b184a2b3a1b3b2a3ba93729395a2b162b062b932a132a49175909870b430b396a2958194a2b3a1b3b2a3ba93906395a2b162b062b932)) = box5674_9_gram42_run40 := by decide +kernel

private def box5674_9_gram42_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram42_run40.bind (run row5674Orientation.signs 8 0x72a5759353b2b261b230213053203297b39672a5a295b184a2b3b2a3ba93729395a2b162b062b932b291b0317590b4302130321053a73297b39672a5a2958194b184a2b340b3b2a3ba937293906395a2b162b062b9326032b031403175909870b4302130321043a93297b39672a5a295b184a2b3b2a3ba937293906395a2b062b9326032a491b031b430213032103297b39672a5b184b091804140317590b430213043a9329772a5a2958194b184a2b3a1b3b2a3ba93729395a2b162b062b932a132a49175909870b430b396a2958194a2b3))).map Grid.toRows)
private def box5674_9_gram42_run48 : Option (Grid 12) := box5674_9_gram42_run48Rows.map Grid.ofRows
private theorem box5674_9_gram42_run48_eq : (box5674_9_gram42_run40.bind (run row5674Orientation.signs 8 0x72a5759353b2b261b230213053203297b39672a5a295b184a2b3b2a3ba93729395a2b162b062b932b291b0317590b4302130321053a73297b39672a5a2958194b184a2b340b3b2a3ba937293906395a2b162b062b9326032b031403175909870b4302130321043a93297b39672a5a295b184a2b3b2a3ba937293906395a2b062b9326032a491b031b430213032103297b39672a5b184b091804140317590b430213043a9329772a5a2958194b184a2b3a1b3b2a3ba93729395a2b162b062b932a132a49175909870b430b396a2958194a2b3)) = box5674_9_gram42_run48 := by decide +kernel

private def box5674_9_gram42_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram42_run48.bind (run row5674Orientation.signs 8 0x72a5759353b2b261b230213053203297b39672a5a295b184a2b3b2a3ba93729395a2b162b062b932b291b0317590b4302130321053a73297b39672a5a2958194b184a2b340b3b2a3ba937293906395a2b162b062b9326032b031403175909870b4302130321043a93297b39672a5a295b184a2b3b2a3ba937293906395a2b062b9326032a491b031b430213032103297b39672a5b184b091804140317590b430213043a9329772a5a2958194b184a2b3a1b3b2a3ba93729395a2b162b062b932a132))).map Grid.toRows)
private def box5674_9_gram42_run56 : Option (Grid 12) := box5674_9_gram42_run56Rows.map Grid.ofRows
private theorem box5674_9_gram42_run56_eq : (box5674_9_gram42_run48.bind (run row5674Orientation.signs 8 0x72a5759353b2b261b230213053203297b39672a5a295b184a2b3b2a3ba93729395a2b162b062b932b291b0317590b4302130321053a73297b39672a5a2958194b184a2b340b3b2a3ba937293906395a2b162b062b9326032b031403175909870b4302130321043a93297b39672a5a295b184a2b3b2a3ba937293906395a2b062b9326032a491b031b430213032103297b39672a5b184b091804140317590b430213043a9329772a5a2958194b184a2b3a1b3b2a3ba93729395a2b162b062b932a132)) = box5674_9_gram42_run56 := by decide +kernel

private def box5674_9_gram42_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram42_run56.bind (run row5674Orientation.signs 8 0x72a5759353b2b261b230213053203297b39672a5a295b184a2b3b2a3ba93729395a2b162b062b932b291b0317590b4302130321053a73297b39672a5a2958194b184a2b340b3b2a3ba937293906395a2b162b062b9326032b031403175909870b4302130321043a93297b39672a5a295b184a2b3b2a3ba937293906395a2b062b9326032a491b031b430213032103297b39672a5b184b091804140317590b430213043a9329772a5a2958194b184a2b3a1b3))).map Grid.toRows)
private def box5674_9_gram42_run64 : Option (Grid 12) := box5674_9_gram42_run64Rows.map Grid.ofRows
private theorem box5674_9_gram42_run64_eq : (box5674_9_gram42_run56.bind (run row5674Orientation.signs 8 0x72a5759353b2b261b230213053203297b39672a5a295b184a2b3b2a3ba93729395a2b162b062b932b291b0317590b4302130321053a73297b39672a5a2958194b184a2b340b3b2a3ba937293906395a2b162b062b9326032b031403175909870b4302130321043a93297b39672a5a295b184a2b3b2a3ba937293906395a2b062b9326032a491b031b430213032103297b39672a5b184b091804140317590b430213043a9329772a5a2958194b184a2b3a1b3)) = box5674_9_gram42_run64 := by decide +kernel

private def box5674_9_gram42_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram42_run64.bind (run row5674Orientation.signs 8 0x72a5759353b2b261b230213053203297b39672a5a295b184a2b3b2a3ba93729395a2b162b062b932b291b0317590b4302130321053a73297b39672a5a2958194b184a2b340b3b2a3ba937293906395a2b162b062b9326032b031403175909870b4302130321043a93297b39672a5a295b184a2b3b2a3ba937293906395a2b062b9326032a491b031b430213032103297b39672a5b184b091804140317590b4302130))).map Grid.toRows)
private def box5674_9_gram42_run72 : Option (Grid 12) := box5674_9_gram42_run72Rows.map Grid.ofRows
private theorem box5674_9_gram42_run72_eq : (box5674_9_gram42_run64.bind (run row5674Orientation.signs 8 0x72a5759353b2b261b230213053203297b39672a5a295b184a2b3b2a3ba93729395a2b162b062b932b291b0317590b4302130321053a73297b39672a5a2958194b184a2b340b3b2a3ba937293906395a2b162b062b9326032b031403175909870b4302130321043a93297b39672a5a295b184a2b3b2a3ba937293906395a2b062b9326032a491b031b430213032103297b39672a5b184b091804140317590b4302130)) = box5674_9_gram42_run72 := by decide +kernel

private def box5674_9_gram42_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram42_run72.bind (run row5674Orientation.signs 8 0x72a5759353b2b261b230213053203297b39672a5a295b184a2b3b2a3ba93729395a2b162b062b932b291b0317590b4302130321053a73297b39672a5a2958194b184a2b340b3b2a3ba937293906395a2b162b062b9326032b031403175909870b4302130321043a93297b39672a5a295b184a2b3b2a3ba937293906395a2b062b9326032a491b031b430213032103297b396))).map Grid.toRows)
private def box5674_9_gram42_run80 : Option (Grid 12) := box5674_9_gram42_run80Rows.map Grid.ofRows
private theorem box5674_9_gram42_run80_eq : (box5674_9_gram42_run72.bind (run row5674Orientation.signs 8 0x72a5759353b2b261b230213053203297b39672a5a295b184a2b3b2a3ba93729395a2b162b062b932b291b0317590b4302130321053a73297b39672a5a2958194b184a2b340b3b2a3ba937293906395a2b162b062b9326032b031403175909870b4302130321043a93297b39672a5a295b184a2b3b2a3ba937293906395a2b062b9326032a491b031b430213032103297b396)) = box5674_9_gram42_run80 := by decide +kernel

private def box5674_9_gram42_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram42_run80.bind (run row5674Orientation.signs 8 0x72a5759353b2b261b230213053203297b39672a5a295b184a2b3b2a3ba93729395a2b162b062b932b291b0317590b4302130321053a73297b39672a5a2958194b184a2b340b3b2a3ba937293906395a2b162b062b9326032b031403175909870b4302130321043a93297b39672a5a295b184a2b3b2a3ba937293906395a2b062b932))).map Grid.toRows)
private def box5674_9_gram42_run88 : Option (Grid 12) := box5674_9_gram42_run88Rows.map Grid.ofRows
private theorem box5674_9_gram42_run88_eq : (box5674_9_gram42_run80.bind (run row5674Orientation.signs 8 0x72a5759353b2b261b230213053203297b39672a5a295b184a2b3b2a3ba93729395a2b162b062b932b291b0317590b4302130321053a73297b39672a5a2958194b184a2b340b3b2a3ba937293906395a2b162b062b9326032b031403175909870b4302130321043a93297b39672a5a295b184a2b3b2a3ba937293906395a2b062b932)) = box5674_9_gram42_run88 := by decide +kernel

private def box5674_9_gram42_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram42_run88.bind (run row5674Orientation.signs 8 0x72a5759353b2b261b230213053203297b39672a5a295b184a2b3b2a3ba93729395a2b162b062b932b291b0317590b4302130321053a73297b39672a5a2958194b184a2b340b3b2a3ba937293906395a2b162b062b9326032b031403175909870b4302130321043a93297b39672a5a295b184))).map Grid.toRows)
private def box5674_9_gram42_run96 : Option (Grid 12) := box5674_9_gram42_run96Rows.map Grid.ofRows
private theorem box5674_9_gram42_run96_eq : (box5674_9_gram42_run88.bind (run row5674Orientation.signs 8 0x72a5759353b2b261b230213053203297b39672a5a295b184a2b3b2a3ba93729395a2b162b062b932b291b0317590b4302130321053a73297b39672a5a2958194b184a2b340b3b2a3ba937293906395a2b162b062b9326032b031403175909870b4302130321043a93297b39672a5a295b184)) = box5674_9_gram42_run96 := by decide +kernel

private def box5674_9_gram42_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram42_run96.bind (run row5674Orientation.signs 8 0x72a5759353b2b261b230213053203297b39672a5a295b184a2b3b2a3ba93729395a2b162b062b932b291b0317590b4302130321053a73297b39672a5a2958194b184a2b340b3b2a3ba937293906395a2b162b062b9326032b031403175909870b430))).map Grid.toRows)
private def box5674_9_gram42_run104 : Option (Grid 12) := box5674_9_gram42_run104Rows.map Grid.ofRows
private theorem box5674_9_gram42_run104_eq : (box5674_9_gram42_run96.bind (run row5674Orientation.signs 8 0x72a5759353b2b261b230213053203297b39672a5a295b184a2b3b2a3ba93729395a2b162b062b932b291b0317590b4302130321053a73297b39672a5a2958194b184a2b340b3b2a3ba937293906395a2b162b062b9326032b031403175909870b430)) = box5674_9_gram42_run104 := by decide +kernel

private def box5674_9_gram42_run112Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram42_run104.bind (run row5674Orientation.signs 8 0x72a5759353b2b261b230213053203297b39672a5a295b184a2b3b2a3ba93729395a2b162b062b932b291b0317590b4302130321053a73297b39672a5a2958194b184a2b340b3b2a3ba937293906395a2b162))).map Grid.toRows)
private def box5674_9_gram42_run112 : Option (Grid 12) := box5674_9_gram42_run112Rows.map Grid.ofRows
private theorem box5674_9_gram42_run112_eq : (box5674_9_gram42_run104.bind (run row5674Orientation.signs 8 0x72a5759353b2b261b230213053203297b39672a5a295b184a2b3b2a3ba93729395a2b162b062b932b291b0317590b4302130321053a73297b39672a5a2958194b184a2b340b3b2a3ba937293906395a2b162)) = box5674_9_gram42_run112 := by decide +kernel

private def box5674_9_gram42_run120Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram42_run112.bind (run row5674Orientation.signs 8 0x72a5759353b2b261b230213053203297b39672a5a295b184a2b3b2a3ba93729395a2b162b062b932b291b0317590b4302130321053a73297b39672a5a2958194b184))).map Grid.toRows)
private def box5674_9_gram42_run120 : Option (Grid 12) := box5674_9_gram42_run120Rows.map Grid.ofRows
private theorem box5674_9_gram42_run120_eq : (box5674_9_gram42_run112.bind (run row5674Orientation.signs 8 0x72a5759353b2b261b230213053203297b39672a5a295b184a2b3b2a3ba93729395a2b162b062b932b291b0317590b4302130321053a73297b39672a5a2958194b184)) = box5674_9_gram42_run120 := by decide +kernel

private def box5674_9_gram42_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram42_run120.bind (run row5674Orientation.signs 8 0x72a5759353b2b261b230213053203297b39672a5a295b184a2b3b2a3ba93729395a2b162b062b932b291b0317590b4302130))).map Grid.toRows)
private def box5674_9_gram42_run128 : Option (Grid 12) := box5674_9_gram42_run128Rows.map Grid.ofRows
private theorem box5674_9_gram42_run128_eq : (box5674_9_gram42_run120.bind (run row5674Orientation.signs 8 0x72a5759353b2b261b230213053203297b39672a5a295b184a2b3b2a3ba93729395a2b162b062b932b291b0317590b4302130)) = box5674_9_gram42_run128 := by decide +kernel

private def box5674_9_gram42_run136Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram42_run128.bind (run row5674Orientation.signs 8 0x72a5759353b2b261b230213053203297b39672a5a295b184a2b3b2a3ba93729395a2))).map Grid.toRows)
private def box5674_9_gram42_run136 : Option (Grid 12) := box5674_9_gram42_run136Rows.map Grid.ofRows
private theorem box5674_9_gram42_run136_eq : (box5674_9_gram42_run128.bind (run row5674Orientation.signs 8 0x72a5759353b2b261b230213053203297b39672a5a295b184a2b3b2a3ba93729395a2)) = box5674_9_gram42_run136 := by decide +kernel

private def box5674_9_gram42_run144Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram42_run136.bind (run row5674Orientation.signs 8 0x72a5759353b2b261b230213053203297b396))).map Grid.toRows)
private def box5674_9_gram42_run144 : Option (Grid 12) := box5674_9_gram42_run144Rows.map Grid.ofRows
private theorem box5674_9_gram42_run144_eq : (box5674_9_gram42_run136.bind (run row5674Orientation.signs 8 0x72a5759353b2b261b230213053203297b396)) = box5674_9_gram42_run144 := by decide +kernel

private def box5674_9_gram42_run152Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram42_run144.bind (run row5674Orientation.signs 1 0x72a5))).map Grid.toRows)
private def box5674_9_gram42_run152 : Option (Grid 12) := box5674_9_gram42_run152Rows.map Grid.ofRows
private theorem box5674_9_gram42_run152_eq : (box5674_9_gram42_run144.bind (run row5674Orientation.signs 1 0x72a5)) = box5674_9_gram42_run152 := by decide +kernel

private theorem box5674_9_gram42_run : box5674_9_gram40_right.bind (run row5674Orientation.signs 153 0x72a5759353b2b261b230213053203297b39672a5a295b184a2b3b2a3ba93729395a2b162b062b932b291b0317590b4302130321053a73297b39672a5a2958194b184a2b340b3b2a3ba937293906395a2b162b062b9326032b031403175909870b4302130321043a93297b39672a5a295b184a2b3b2a3ba937293906395a2b062b9326032a491b031b430213032103297b39672a5b184b091804140317590b430213043a9329772a5a2958194b184a2b3a1b3b2a3ba93729395a2b162b062b932a132a49175909870b430b396a2958194a2b3a1b3b2a3ba93906395a2b162b062b932a132603298703210b396a295a2b3b2a3ba93906395a25062b932603221303210b396a295a2b3b2a3ba9395a2b93221303210b396a295a2b3b2a3ba9395a2b9322130a397b3963296b293a293a193b932) = box5674_9_gram42_run152 :=
  run_from_eq row5674Orientation.signs 8 145 0x72a5759353b2b261b230213053203297b39672a5a295b184a2b3b2a3ba93729395a2b162b062b932b291b0317590b4302130321053a73297b39672a5a2958194b184a2b340b3b2a3ba937293906395a2b162b062b9326032b031403175909870b4302130321043a93297b39672a5a295b184a2b3b2a3ba937293906395a2b062b9326032a491b031b430213032103297b39672a5b184b091804140317590b430213043a9329772a5a2958194b184a2b3a1b3b2a3ba93729395a2b162b062b932a132a49175909870b430b396a2958194a2b3a1b3b2a3ba93906395a2b162b062b932a132603298703210b396a295a2b3b2a3ba93906395a25062b932603221303210b396a295a2b3b2a3ba9395a2b93221303210b396a295a2b3b2a3ba9395a2b9322130a397b3963296b293a293a193b932 box5674_9_gram42_run0_eq (run_from_eq row5674Orientation.signs 8 137 0x72a5759353b2b261b230213053203297b39672a5a295b184a2b3b2a3ba93729395a2b162b062b932b291b0317590b4302130321053a73297b39672a5a2958194b184a2b340b3b2a3ba937293906395a2b162b062b9326032b031403175909870b4302130321043a93297b39672a5a295b184a2b3b2a3ba937293906395a2b062b9326032a491b031b430213032103297b39672a5b184b091804140317590b430213043a9329772a5a2958194b184a2b3a1b3b2a3ba93729395a2b162b062b932a132a49175909870b430b396a2958194a2b3a1b3b2a3ba93906395a2b162b062b932a132603298703210b396a295a2b3b2a3ba93906395a25062b932603221303210b396a295a2b3b2a3ba9395a2b93221303210b396a295a2b3b2a3ba9395a2b932 box5674_9_gram42_run8_eq (run_from_eq row5674Orientation.signs 8 129 0x72a5759353b2b261b230213053203297b39672a5a295b184a2b3b2a3ba93729395a2b162b062b932b291b0317590b4302130321053a73297b39672a5a2958194b184a2b340b3b2a3ba937293906395a2b162b062b9326032b031403175909870b4302130321043a93297b39672a5a295b184a2b3b2a3ba937293906395a2b062b9326032a491b031b430213032103297b39672a5b184b091804140317590b430213043a9329772a5a2958194b184a2b3a1b3b2a3ba93729395a2b162b062b932a132a49175909870b430b396a2958194a2b3a1b3b2a3ba93906395a2b162b062b932a132603298703210b396a295a2b3b2a3ba93906395a25062b932603221303210b396a295a2b3b2a3ba9395a2b9322130 box5674_9_gram42_run16_eq (run_from_eq row5674Orientation.signs 8 121 0x72a5759353b2b261b230213053203297b39672a5a295b184a2b3b2a3ba93729395a2b162b062b932b291b0317590b4302130321053a73297b39672a5a2958194b184a2b340b3b2a3ba937293906395a2b162b062b9326032b031403175909870b4302130321043a93297b39672a5a295b184a2b3b2a3ba937293906395a2b062b9326032a491b031b430213032103297b39672a5b184b091804140317590b430213043a9329772a5a2958194b184a2b3a1b3b2a3ba93729395a2b162b062b932a132a49175909870b430b396a2958194a2b3a1b3b2a3ba93906395a2b162b062b932a132603298703210b396a295a2b3b2a3ba93906395a25062b932603221303210 box5674_9_gram42_run24_eq (run_from_eq row5674Orientation.signs 8 113 0x72a5759353b2b261b230213053203297b39672a5a295b184a2b3b2a3ba93729395a2b162b062b932b291b0317590b4302130321053a73297b39672a5a2958194b184a2b340b3b2a3ba937293906395a2b162b062b9326032b031403175909870b4302130321043a93297b39672a5a295b184a2b3b2a3ba937293906395a2b062b9326032a491b031b430213032103297b39672a5b184b091804140317590b430213043a9329772a5a2958194b184a2b3a1b3b2a3ba93729395a2b162b062b932a132a49175909870b430b396a2958194a2b3a1b3b2a3ba93906395a2b162b062b932a132603298703210b396a295a2b3b2a3 box5674_9_gram42_run32_eq (run_from_eq row5674Orientation.signs 8 105 0x72a5759353b2b261b230213053203297b39672a5a295b184a2b3b2a3ba93729395a2b162b062b932b291b0317590b4302130321053a73297b39672a5a2958194b184a2b340b3b2a3ba937293906395a2b162b062b9326032b031403175909870b4302130321043a93297b39672a5a295b184a2b3b2a3ba937293906395a2b062b9326032a491b031b430213032103297b39672a5b184b091804140317590b430213043a9329772a5a2958194b184a2b3a1b3b2a3ba93729395a2b162b062b932a132a49175909870b430b396a2958194a2b3a1b3b2a3ba93906395a2b162b062b932 box5674_9_gram42_run40_eq (run_from_eq row5674Orientation.signs 8 97 0x72a5759353b2b261b230213053203297b39672a5a295b184a2b3b2a3ba93729395a2b162b062b932b291b0317590b4302130321053a73297b39672a5a2958194b184a2b340b3b2a3ba937293906395a2b162b062b9326032b031403175909870b4302130321043a93297b39672a5a295b184a2b3b2a3ba937293906395a2b062b9326032a491b031b430213032103297b39672a5b184b091804140317590b430213043a9329772a5a2958194b184a2b3a1b3b2a3ba93729395a2b162b062b932a132a49175909870b430b396a2958194a2b3 box5674_9_gram42_run48_eq (run_from_eq row5674Orientation.signs 8 89 0x72a5759353b2b261b230213053203297b39672a5a295b184a2b3b2a3ba93729395a2b162b062b932b291b0317590b4302130321053a73297b39672a5a2958194b184a2b340b3b2a3ba937293906395a2b162b062b9326032b031403175909870b4302130321043a93297b39672a5a295b184a2b3b2a3ba937293906395a2b062b9326032a491b031b430213032103297b39672a5b184b091804140317590b430213043a9329772a5a2958194b184a2b3a1b3b2a3ba93729395a2b162b062b932a132 box5674_9_gram42_run56_eq (run_from_eq row5674Orientation.signs 8 81 0x72a5759353b2b261b230213053203297b39672a5a295b184a2b3b2a3ba93729395a2b162b062b932b291b0317590b4302130321053a73297b39672a5a2958194b184a2b340b3b2a3ba937293906395a2b162b062b9326032b031403175909870b4302130321043a93297b39672a5a295b184a2b3b2a3ba937293906395a2b062b9326032a491b031b430213032103297b39672a5b184b091804140317590b430213043a9329772a5a2958194b184a2b3a1b3 box5674_9_gram42_run64_eq (run_from_eq row5674Orientation.signs 8 73 0x72a5759353b2b261b230213053203297b39672a5a295b184a2b3b2a3ba93729395a2b162b062b932b291b0317590b4302130321053a73297b39672a5a2958194b184a2b340b3b2a3ba937293906395a2b162b062b9326032b031403175909870b4302130321043a93297b39672a5a295b184a2b3b2a3ba937293906395a2b062b9326032a491b031b430213032103297b39672a5b184b091804140317590b4302130 box5674_9_gram42_run72_eq (run_from_eq row5674Orientation.signs 8 65 0x72a5759353b2b261b230213053203297b39672a5a295b184a2b3b2a3ba93729395a2b162b062b932b291b0317590b4302130321053a73297b39672a5a2958194b184a2b340b3b2a3ba937293906395a2b162b062b9326032b031403175909870b4302130321043a93297b39672a5a295b184a2b3b2a3ba937293906395a2b062b9326032a491b031b430213032103297b396 box5674_9_gram42_run80_eq (run_from_eq row5674Orientation.signs 8 57 0x72a5759353b2b261b230213053203297b39672a5a295b184a2b3b2a3ba93729395a2b162b062b932b291b0317590b4302130321053a73297b39672a5a2958194b184a2b340b3b2a3ba937293906395a2b162b062b9326032b031403175909870b4302130321043a93297b39672a5a295b184a2b3b2a3ba937293906395a2b062b932 box5674_9_gram42_run88_eq (run_from_eq row5674Orientation.signs 8 49 0x72a5759353b2b261b230213053203297b39672a5a295b184a2b3b2a3ba93729395a2b162b062b932b291b0317590b4302130321053a73297b39672a5a2958194b184a2b340b3b2a3ba937293906395a2b162b062b9326032b031403175909870b4302130321043a93297b39672a5a295b184 box5674_9_gram42_run96_eq (run_from_eq row5674Orientation.signs 8 41 0x72a5759353b2b261b230213053203297b39672a5a295b184a2b3b2a3ba93729395a2b162b062b932b291b0317590b4302130321053a73297b39672a5a2958194b184a2b340b3b2a3ba937293906395a2b162b062b9326032b031403175909870b430 box5674_9_gram42_run104_eq (run_from_eq row5674Orientation.signs 8 33 0x72a5759353b2b261b230213053203297b39672a5a295b184a2b3b2a3ba93729395a2b162b062b932b291b0317590b4302130321053a73297b39672a5a2958194b184a2b340b3b2a3ba937293906395a2b162 box5674_9_gram42_run112_eq (run_from_eq row5674Orientation.signs 8 25 0x72a5759353b2b261b230213053203297b39672a5a295b184a2b3b2a3ba93729395a2b162b062b932b291b0317590b4302130321053a73297b39672a5a2958194b184 box5674_9_gram42_run120_eq (run_from_eq row5674Orientation.signs 8 17 0x72a5759353b2b261b230213053203297b39672a5a295b184a2b3b2a3ba93729395a2b162b062b932b291b0317590b4302130 box5674_9_gram42_run128_eq (run_from_eq row5674Orientation.signs 8 9 0x72a5759353b2b261b230213053203297b39672a5a295b184a2b3b2a3ba93729395a2 box5674_9_gram42_run136_eq (run_from_eq row5674Orientation.signs 8 1 0x72a5759353b2b261b230213053203297b396 box5674_9_gram42_run144_eq (box5674_9_gram42_run152_eq)))))))))))))))))))

def box5674_9_gram42 : Tree 12 := .close 153 0x72a5759353b2b261b230213053203297b39672a5a295b184a2b3b2a3ba93729395a2b162b062b932b291b0317590b4302130321053a73297b39672a5a2958194b184a2b340b3b2a3ba937293906395a2b162b062b9326032b031403175909870b4302130321043a93297b39672a5a295b184a2b3b2a3ba937293906395a2b062b9326032a491b031b430213032103297b39672a5b184b091804140317590b430213043a9329772a5a2958194b184a2b3a1b3b2a3ba93729395a2b162b062b932a132a49175909870b430b396a2958194a2b3a1b3b2a3ba93906395a2b162b062b932a132603298703210b396a295a2b3b2a3ba93906395a25062b932603221303210b396a295a2b3b2a3ba9395a2b93221303210b396a295a2b3b2a3ba9395a2b9322130a397b3963296b293a293a193b932
private theorem box5674_9_gram42_checked : box5674_9_gram42.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram40_right = true :=
  Tree.checkToFrom_close_eq box5674_9_gram42_run (by decide +kernel)

def box5674_9_gram40 : Tree 12 := .split 4 0x8041403180434391 3 9 (-148343757278399) box5674_9_gram41 box5674_9_gram42
private theorem box5674_9_gram40_checked : box5674_9_gram40.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram36_right = true :=
  Tree.checkToFrom_split_eq box5674_9_gram40_run box5674_9_gram40_left_eq box5674_9_gram40_right_eq box5674_9_gram41_checked box5674_9_gram42_checked

def box5674_9_gram36 : Tree 12 := .split 2 0xa295a397 1 9 (44353861350717) box5674_9_gram37 box5674_9_gram40
private theorem box5674_9_gram36_checked : box5674_9_gram36.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram28_right = true :=
  Tree.checkToFrom_split_eq box5674_9_gram36_run box5674_9_gram36_left_eq box5674_9_gram36_right_eq box5674_9_gram37_checked box5674_9_gram40_checked

def box5674_9_gram28 : Tree 12 := .split 4 0xb396b932b2939063 7 9 (-138420428953119) box5674_9_gram29 box5674_9_gram36
private theorem box5674_9_gram28_checked : box5674_9_gram28.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram20_right = true :=
  Tree.checkToFrom_split_eq box5674_9_gram28_run box5674_9_gram28_left_eq box5674_9_gram28_right_eq box5674_9_gram29_checked box5674_9_gram36_checked

def box5674_9_gram20 : Tree 12 := .split 0 0x0 3 9 (-168056585588213) box5674_9_gram21 box5674_9_gram28
theorem box5674_9_gram20_checked : box5674_9_gram20.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram19_left = true :=
  Tree.checkToFrom_split_eq box5674_9_gram20_run box5674_9_gram20_left_eq box5674_9_gram20_right_eq box5674_9_gram21_checked box5674_9_gram28_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
